# exports/ — frozen verification bundles (public copies)

Dated, self-contained bundles exported at project freeze points. These
are the *verification-relevant* contents of the original frozen bundles:
process files (day-level research logs, conjecture notes, trajectory
narratives, duplicate companion zips) were removed from the public
copies, and each bundle's README carries a note saying exactly what was
removed. The SHA-256 manifests under `provenance/` are kept unmodified
from freeze time, so the removed files remain identifiable by hash; the
complete originals are preserved by the author and are available on
request.

| Bundle | Contents |
|---|---|
| `complete_classification_bundle_2026-08-02/` | the citable artifact bundle: results-registry snapshot, theorem write-ups (R1–R2, T6, T7, T8 dyadic separator, L2), msolve/Macaulay2 certificates for d = 6, 7, 8, 10 and the even-escape ladder, certified frames, `selftest.py` (top-level spot checks), SHA-256 provenance manifest |
| `d4_solutions_bundle_2026-08-02/` | the (4, 11) solution study: certified frames, 7,487 numerical winners across 8 families, `quick_verify.py` |
| `twoline_program_bundle_2026-08-02/` | the two-line program: the exact (6, 19) theorem with certificates, the (4, 11) two-line re-proof, generator code, results, provenance |

To re-run the top-level self-test:

```bash
cd complete_classification_bundle_2026-08-02 && python3 selftest.py
```
