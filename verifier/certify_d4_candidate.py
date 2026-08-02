"""d=4 채굴 승자 → exact 3중 인증 원스톱 러너 (2026-08-02).

지난밤 #7887 인증은 세션 임시 스크립트였다 — 같은 절차의 재사용 가능한 판.

절차:
  1. DB에서 genome 로드 → 열 게이지(각 열 최대성분을 양의 실수로) → 격자 D 반올림
     (가우스 정수, |성분| ≤ D).
  2. 수치 재확인 — 반올림이 basin을 밀어낼 수 있음이 실측됨 (D=24·32에서 실수해
     2개 출현 사례): kernel 차원 5, 총차수 20경로, 실수해 0, heavy 공격 μ₂.
     실패하면 다음 D로.
  3. frames/frame_d4_m11_<name>.json 기록 (CONVENTION §9 hcoord 지향).
  4. exact 3중: msolve Route G, msolve Route C(6 charts), M2 elimination route.

사용:
  python3 verifier/certify_d4_candidate.py --db miner/data/ab_d4_gate.sqlite \
      --id 1234 --name evolved2
"""

from __future__ import annotations

import argparse
import json
import re
import sqlite3
import subprocess
import sys
import time
from pathlib import Path

import numpy as np

ROOT = Path(__file__).resolve().parents[1]
sys.path.insert(0, str(ROOT))

from miner.attacks import HEAVY_BUDGET, attack_ensemble          # noqa: E402
from miner.db import genome_array                                # noqa: E402
from miner.geometry import kernel_data                           # noqa: E402
from miner.homotopy import solve_totaldegree_kernel              # noqa: E402

M2_TEMPLATE = ROOT / "verifier" / "candidate_elimination_certificate.m2"


def column_gauge(A: np.ndarray) -> np.ndarray:
    """각 열의 최대 |성분|을 양의 실수로 만드는 위상 게이지."""
    B = A.copy()
    for j in range(A.shape[1]):
        k = int(np.argmax(np.abs(B[:, j])))
        ph = B[k, j] / abs(B[k, j])
        B[:, j] = B[:, j] / ph
    return B


def rationalize(A: np.ndarray, D: int) -> np.ndarray:
    """열 게이지 후 성분별 D배 반올림 → 가우스 정수 행렬 (스케일은 게이지 자유)."""
    G = column_gauge(A / np.linalg.norm(A, axis=0, keepdims=True))
    scale = np.abs(G).max(axis=0, keepdims=True)
    return np.round(D * G / scale).astype(np.complex128)


def numeric_recheck(A_int: np.ndarray) -> dict:
    A = A_int / np.linalg.norm(A_int, axis=0, keepdims=True)
    kd = kernel_data(A)
    if kd["s"] != 5:
        return {"ok": False, "why": f"kernel 차원 {kd['s']} != 5"}
    sol = solve_totaldegree_kernel(kd["B"], seed=11)
    mg = sol["margins"]
    n_real = int((mg < 1e-6).sum()) if len(mg) else -1
    if sol["n_solutions"] != 20 or n_real != 0:
        return {"ok": False, "why": f"해 {sol['n_solutions']}, 실수해 {n_real}"}
    atk = attack_ensemble(A, kd["K"], 4, seed=99, budget=HEAVY_BUDGET)
    return {"ok": True, "n_solutions": 20, "n_real": 0,
            "delta_min": float(mg.min()), "mu2_heavy": float(atk["mu2_upper"])}


def write_frame_json(A_int: np.ndarray, path: Path, name: str, prov: str, chk: dict):
    js = {"name": name, "d": 4, "m": 11, "orientation": "columns",
          "field": "Q(i) — 가우스 정수 성분", "source": prov,
          "status": ("NUMERICAL (exact 인증 전): 반올림 후 재확인 — "
                     f"복소해 20, 실수해 0, δ_min={chk['delta_min']:.4f}, "
                     f"μ2={chk['mu2_heavy']:.2e}"),
          "A_re": np.real(A_int).astype(int).tolist(),
          "A_im": np.imag(A_int).astype(int).tolist()}
    path.write_text(json.dumps(js, indent=1))


def m2_entry(z: complex) -> str:
    a, b = int(round(z.real)), int(round(z.imag))
    if b == 0:
        return str(a)
    jj = f"{b}*jj" if abs(b) != 1 else ("jj" if b > 0 else "-jj")
    if a == 0:
        return jj
    return f"{a}+{jj}" if b > 0 else f"{a}{jj}"


def write_m2(A_int: np.ndarray, path: Path, label: str, frame_rel: str):
    tpl = M2_TEMPLATE.read_text()
    rows = [(" " * 4) + "{" + ",".join(m2_entry(A_int[i, j]) for i in range(4)) + "}"
            for j in range(11)]
    new_v = "V = {\n" + ",\n".join(rows) + "\n    };"
    tpl = re.sub(r"V = \{.*?\};", new_v, tpl, count=1, flags=re.S)
    tpl = re.sub(r'SYSTEM=\S+"', f'SYSTEM={label}"', tpl, count=1)
    header = (f"-- 자동 생성 ({time.strftime('%Y-%m-%d')}): {frame_rel} 에 대한\n"
              f"-- Vinzant 원증명 route 인증서. 생성기: verifier/certify_d4_candidate.py\n")
    tpl = re.sub(r"\A(-- .*?\n)+", header, tpl, count=1)
    path.write_text(tpl)


def run_and_capture(cmd: list[str], timeout: int = 1800) -> tuple[int, str]:
    r = subprocess.run(cmd, capture_output=True, text=True, timeout=timeout, cwd=ROOT)
    return r.returncode, r.stdout + r.stderr


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--db", required=True)
    ap.add_argument("--id", type=int, required=True)
    ap.add_argument("--name", required=True, help="frames/frame_d4_m11_<name>.json")
    ap.add_argument("--grids", default="48,64,96")
    args = ap.parse_args()

    con = sqlite3.connect(f"file:{args.db}?mode=ro", uri=True)
    row = con.execute("SELECT d, m, genome, mu2_prov FROM configs WHERE id=?",
                      (args.id,)).fetchone()
    con.close()
    if row is None:
        sys.exit(f"config #{args.id} 없음")
    A = genome_array(row[2], row[0], row[1])
    print(f"[load] #{args.id} score={row[3]:.3f}")

    chosen = None
    for D in (int(x) for x in args.grids.split(",")):
        A_int = rationalize(A, D)
        chk = numeric_recheck(A_int)
        print(f"[grid D={D}] {'OK ' + str(chk) if chk['ok'] else '탈락: ' + chk['why']}")
        if chk["ok"]:
            chosen = (D, A_int, chk)
            break
    if chosen is None:
        sys.exit("모든 격자에서 수치 재확인 실패 — 반올림이 basin을 벗어남")
    D, A_int, chk = chosen

    frame_path = ROOT / "frames" / f"frame_d4_m11_{args.name}.json"
    prov = (f"miner 진화 챔피언 #{args.id} ({Path(args.db).name}, "
            f"{time.strftime('%Y-%m-%d')})을 열 게이지 후 격자 D={D}로 반올림. "
            f"가우스 정수, |성분|≤{D}. 수치 재확인(반올림 후): 복소해 20, 실수해 0, "
            f"δ_min={chk['delta_min']:.4f}, μ2={chk['mu2_heavy']:.2e}")
    write_frame_json(A_int, frame_path, f"evolved-candidate-{args.name}", prov, chk)
    print(f"[frame] {frame_path}")

    results = {}
    rc, out = run_and_capture(
        [sys.executable, "verifier/run_msolve_kernel.py", str(frame_path)])
    results["routeG"] = "PASS" if "PASS: 0차원, REAL_COUNT=0" in out else "FAIL"
    print(f"[Route G] {results['routeG']}\n" + "\n".join(
        l for l in out.splitlines() if l.startswith("[")))

    rc, out = run_and_capture(
        [sys.executable, "verifier/run_msolve_charts_local.py", str(frame_path)])
    results["routeC"] = "PASS" if "PASS" in out and "FAIL" not in out else "FAIL"
    print(f"[Route C] {results['routeC']}\n" + "\n".join(
        l for l in out.splitlines() if l.startswith("[")))

    m2_path = ROOT / "verifier" / f"{args.name}_elimination_certificate.m2"
    write_m2(A_int, m2_path, f"EVOLVED_D4_M11_{args.name.upper()}_GRID{D}_ELIMINATION_ROUTE",
             frame_path.relative_to(ROOT).as_posix())
    rc, out = run_and_capture(["M2", "--script", str(m2_path)], timeout=3600)
    results["m2"] = "PASS" if "STATUS=PASS_CANDIDATE_CERTIFICATE" in out else "FAIL"
    print(f"[M2 elimination] {results['m2']}\n" + "\n".join(
        l for l in out.splitlines() if "=" in l[:40]))

    all_pass = all(v == "PASS" for v in results.values())
    if all_pass:
        js = json.loads(frame_path.read_text())
        js["status"] = (f"EXACT-CERTIFIED ({time.strftime('%Y-%m-%d')}, 정식 run 기록 전): "
                        "① msolve Route G(전역 kernel): 0차원·REAL_COUNT=0 "
                        "② msolve Route C(6 principal chart): 전 차트 0차원·REAL_COUNT=0 "
                        "③ M2 RealRoots elimination route: PASS_CANDIDATE_CERTIFICATE")
        frame_path.write_text(json.dumps(js, indent=1))
    print(f"\n[최종] {results}  {'✓ EXACT-CERTIFIED' if all_pass else '✗ 미인증'}")
    return 0 if all_pass else 1


if __name__ == "__main__":
    sys.exit(main())
