좋다. 이번 라운드에서 다른 채팅들의 결론을 합쳐 감사하다가, **다음 단계가 사실상 세 번 열렸습니다.** 가장 큰 결론부터 말하면:

[
\boxed{m_{\mathbb C}(9)=32}
]

입니다. 따라서 (d=9,m=31) 탐색은 특정 two-line 설계가 어려운 정도가 아니라 **모든 프레임에 대해 불가능**합니다.

## 1. 전 짝수 차원 (4d-5) 정리

다른 채팅에서 제안됐던 “small-(|\cos\varphi|) resonant escape”를 독립적으로 다시 유도했습니다. 결과는 다음입니다.

[
\boxed{\text{모든 짝수 }d\ge4\text{에 대해 }\mathrm{PR}(d)}
]

따라서

[
\boxed{m_{\mathbb C}(d)\le4d-5\qquad(d\ge4\text{ even}).}
]

구체적으로 (D=d-1), 서로 다른 양의 (\lambda_1,\dots,\lambda_D)에서 양의 근 두 개 (a,b)를 생략하고

[
S=
{-\lambda_1,\ldots,-\lambda_D}
\cup
{\lambda_j:j\notin{a,b}}
]

를 사용합니다. 각도는 유리 피타고라스 열

[
\zeta_N=
\frac{-(2N+1)+2N(N+1)i}{2N^2+2N+1}
\longrightarrow i
]

입니다.

핵심은 (\zeta=i), 즉 (c=\cos\varphi=0)에서 표준 fiber를 그냥 대입하는 대신 first jet까지 보존하는 blow-up입니다. 공명 fiber의 실점은

[
U(t)=H(t)P(t^2),\qquad V(t)=H(t)Q(t^2)
]

로 분해되고, exact 항등식

[
\left.\partial_c\widehat{\mathcal W}*c(U,V)\right|*{c=0}
========================================================

2t^2H(it)H(-it)\operatorname{Wr}(P,Q)(-t^2)
]

을 얻습니다. 목표 다항식의 양의 근 두 개를 생략한 구조 때문에 실점은

[
N_H(x)\operatorname{Wr}(P,Q)(-x)
================================

\gamma E(x),
\qquad
N_H(x)=|H(i\sqrt{x})|^2\ge0
]

를 만족해야 합니다. (E)는 서로 다른 양의 단순근만 갖습니다. 따라서 (N_H\mid E)이면서 (N_H\ge0)이므로 (N_H)는 상수, 즉 (H)도 상수여야 합니다. 이어지는 차수 비교가

[
2\max(\deg P,\deg Q)=D=d-1
]

을 강제합니다. 짝수 (d)에서는 (D)가 홀수이므로 불가능합니다.

실 Grassmannian의 compactness로 충분히 작은 비영 (c)에서도 real fiber가 계속 비고, 위 (\zeta_N)은 root of unity가 아니므로 ((\mathrm{NR}_d))도 자동으로 성립합니다. 일반 two-line 환원 정리와 결합하면 결과가 나옵니다.

이 증명은 임의 정수계수 (H,P,Q)에 대한 exact (\mathbb Q) 항등식 검사와, 기존 (d=8,N=6) 표준 시스템과 일반 생성기의 primitive polynomial support 완전 일치까지 통과했습니다. 다만 프로젝트 정리 registry에 올리기 전 다른 에이전트의 손감사는 한 번 더 받는 편이 좋습니다.

[전 짝수 차원 증명](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/ALL_EVEN_RESONANT_THEOREM.md)
[exact first-jet 항등식 검사기](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/verify_resonant_factorization.py)
[항등식 검사 기록](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/resonant_factorization_check.json)
[임의 짝수 (d,N) 표준 시스템 생성기](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/generate_all_even_family.py)

논리적으로는 이 증명만으로 모든 짝수 (d)의 존재정리가 끝납니다. 다만 현재 증명은 각 (d)의 닫힌형식 (N_0(d))을 주지 않고 “충분히 큰 모든 (N)”을 줍니다. 따라서 공개 가능한 작은 explicit witness를 원한다면 각 차원의 finite (N) exact 판정 또는 정량적 (N_0(d)) 추출이 별도로 필요합니다.

예를 들어 다음 (d=12,m=43,N=20) 입력은 생성했고 exact rank도 확인했지만, 이 특정 (N=20)의 실해-0은 아직 인증되지 않았습니다.

[(d=12,N=20) msolve 입력](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/all_even_candidates/d12_N20_omit2_5.ms)
[(d=12,N=20) Gaussian-integer frame](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/all_even_candidates/d12_N20_omit2_5_frame.json)
[(d=12,N=20) manifest와 rank certificate](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/all_even_candidates/d12_N20_omit2_5_manifest.json)

## 2. 모든 차원의 exact real-form rank obstruction

기존 (d=9)의 “복소 방향 최소 15개” 장벽을 모든 차원으로 확장했습니다.

측정벡터를

[
a_j=\alpha_j+i\beta_j
]

라 하고

[
b_j=\alpha_j\wedge\beta_j\in\Lambda^2\mathbb R^d
]

를 만듭니다. 그러면 (x=u+iv)와 (\bar x)의 측정 차이는

[
|a_j^\dagger x|^2-|a_j^\dagger\bar x|^2
=======================================

4\langle b_j,u\wedge v\rangle
]

입니다.

이제

[
2^q\le d-1<2^{q+1}
]

이라 하면 real Grassmannian 위 Plücker line bundle의 첫 Stiefel–Whitney class 높이가 정확히

[
h(d)=2^{q+1}-2
]

임을 mod-2 Schubert calculus로 계산할 수 있습니다. 따라서

[
\boxed{
\operatorname{rank}_{\mathbb R}
\operatorname{span}{\Re a_j\wedge\Im a_j}
\le h(d)
\quad\Longrightarrow\quad
A\text{ is not PR}.
}
]

즉 PR의 필요조건은

[
\boxed{
\operatorname{rank}_{\mathbb R}
\operatorname{span}{\Re a_j\wedge\Im a_j}
\ge
2^{\lfloor\log_2(d-1)\rfloor+1}-1.
}
]

단순히 genuinely complex 측정의 개수를 세는 것보다 강합니다. 복소 방향이 많더라도 bivector들이 낮은 차원에 몰리면 solver를 돌릴 필요 없이 즉시 탈락입니다.

예를 들어 (d=9,\dots,16)에서는 모두 bivector rank가 적어도 (15)여야 합니다. (m=31,d=9)에서는 한 공통 real form에 속하는 측정방향이 많아야 (16)개입니다.

[Stiefel–Whitney 높이 정리](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/REAL_FORM_W1_HEIGHT_OBSTRUCTION.md)
[exact Pieri/높이 검증기](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/verify_real_form_height.py)
[(d\le256) 검증 기록](sandbox:/mnt/data/phase_retrieval_frontier_2026-08-02/real_form_height_check.json)

## 3. 더 큰 돌파구: (d=9,m=31)은 전역적으로 불가능

real-form 장벽을 일반 rank-(\le2) Hermitian kernel criterion으로 올리면 훨씬 강한 결과가 나옵니다.

복소 사영 결정다양체

[
X_{d,2}
=======

{[Q]\in\mathbb P(M_d(\mathbb C)):\operatorname{rank}Q\le2}
]

를 생각합니다. 그 차원은

[
\dim X_{d,2}=4d-5
]

이고 차수는

[
\Delta_d
========

\frac{(2d-3)!(2d-4)!}
{(d-1)!^2(d-2)!^2}.
]

이 수의 2-adic valuation은 정확히

[
\boxed{
\nu_2(\Delta_d)
===============

2\bigl(s_2(d-1)-1\bigr),
}
]

여기서 (s_2(n))은 (n)의 이진표현에 있는 (1)의 개수입니다. 따라서

[
\boxed{
\Delta_d\text{ is odd}
\iff
d-1\text{ is a power of }2.
}
]

프레임 (A)의 측정연산자

[
\mathcal L_A:\operatorname{Herm}(d)\to\mathbb R^m
]

의 사영 kernel은 실 선형부분공간입니다. Phase retrieval의 필요충분 조건은 이 kernel이 비영 rank-(\le2) Hermitian 행렬을 포함하지 않는 것입니다.

그런데 (d-1)이 2의 거듭제곱이고 (m\le4d-5)이면, (X_{d,2})의 차수가 홀수이므로 odd-degree real intersection 논증에 의해

[
\mathbb P(\ker\mathcal L_A)
\cap X_{d,2}(\mathbb R)\ne\varnothing.
]

여기서 (X_{d,2}(\mathbb R))은 정확히 projective Hermitian rank-(\le2) locus입니다. 따라서 모든 그런 프레임은 실패합니다.

결론:

[
\boxed{
d=2^q+1
\quad\Longrightarrow\quad
m_{\mathbb C}(d)\ge4d-4.
}
]

프로젝트에서 사용하는 표준 generic upper (m_{\mathbb C}(d)\le4d-4)와 결합하면

[
\boxed{
m_{\mathbb C}(2^q+1)=4(2^q+1)-4.
}
]

특히

[
\Delta_9
========

# \frac{15!,14!}{8!^2,7!^2}

2,760,615
]

는 홀수이므로

[
\boxed{m_{\mathbb C}(9)=32.}
]

따라서 (d=9,m=31)에서는 (17+13+1), (16+15), 완전 generic Gaussian frame 등 **어떤 설계도 성공할 수 없습니다.** 이제 (d=9) 계산은 (m=31) 후보 탐색을 중지하고, (m=32)에서 작은 정수·유리 explicit certificate를 찾는 문제로 전환해야 합니다.

같은 논증은

[
d=2,3,5,9,17,33,\ldots
]

에서 정확한 (4d-4) 값을 줍니다. (d=7,8,10)의 결정다양체 차수는 짝수이므로 각각의 (4d-5) 성공과도 정확히 양립합니다.

이 마지막 결정다양체 parity 정리는 현재 수식 유도와 수치 parity 점검까지 끝났지만, 도구 시간이 끝나 별도 Markdown·검증 파일로 아직 묶지 못했습니다. 또한 수학적 결과의 **문헌 신규성**은 아직 조사하지 않았습니다. 프로젝트 내부적으로는 완결된 새 논증이지만, 외부 최초성 주장은 문헌 확인 뒤에 해야 합니다.

## 업데이트된 전선

현재 상태는 이렇게 정리됩니다.

[
\begin{array}{c|c}
\text{차원}&\text{상태}\ \hline
d=7&m_{\mathbb C}(7)\le23\quad\text{exact}\
d=8&m_{\mathbb C}(8)\le27\quad\text{exact}\
d=9&m_{\mathbb C}(9)=32\quad\text{새 parity 정리}\
d=10&m_{\mathbb C}(10)\le35\quad\text{exact}\
d\ge4\text{ even}&m_{\mathbb C}(d)\le4d-5\quad\text{resonant theorem}\
d=2^q+1&m_{\mathbb C}(d)=4d-4\quad\text{determinantal odd-degree theorem}
\end{array}
]

다른 채팅의 “모든 짝수 차원” 방향은 독립 재유도 결과 맞았습니다. 반면 (d=9)의 (m=31) 탐색 방향은 이제 완전히 닫혔습니다. 다음 계산적 frontier는 **(d=11,m=39)***또는 **(d=9,m=32)의*작고 예쁜 explicit exact frame**, 그리고 all-even 정리의 **명시적 (N_0(d))** 추출입니다.
