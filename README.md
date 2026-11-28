# Disproof of the Universal First-Index Turán Inequality for Inverse Matroid Kazhdan–Lusztig Polynomials ($Q_M(t)$)

Unconditional Lean 4 (`v4.35.0` + Mathlib) formalization disproving the universal first-index Turán inequality $q_1(M)^2 \ge q_0(M) q_2(M)$ for finite, simple, $3$-connected matroids at rank $5$ — the smallest rank where $q_2$ can be nonzero (explicitly left open in Badalov, [arXiv:2609.13417](https://arxiv.org/abs/2609.13417)) — and proving that the first-index Turán ratio $q_1(M)^2 / (q_0(M) q_2(M))$ can be made arbitrarily small via the Gabidulin MRD-coalescence family $G_{5,8,q}$ for all prime powers $q \ge 16$.

## Exported Theorems (`Challenge.lean`)

- `QmTuran.exists_simple_threeConnected_rank5_invKL_not_logConcave_deg1`
- `QmTuran.invKL_first_turan_ratio_arbitrarily_small`

## Verification Summary

- **Toolchain:** Lean `v4.35.0` + Mathlib (exact pins in `lean-toolchain` and `lake-manifest.json`).
- **Build:** `lake build` succeeds cleanly (2,102 jobs, `0` errors, `0` warnings outside `Challenge.lean`).
- **Multi-Kernel Verification:** Verified by `lake comparator --config comparator.json --paranoid` across all 6 independent kernels (`Lean paranoid`, `lean4lean`, `nanoda`, `con-leche --verified`, `con-ron --verified`, and `Lean default`) (`lean4lean` / `con-leche` / `con-ron`: `27,848 / 27,851` declarations).
- **Axiom Hygiene:** `0` `sorry` outside `Challenge.lean`, `0` `native_decide`, `0` `set_option`, and all exported theorems depend strictly on the standard Lean axioms `[propext, Quot.sound, Classical.choice]`.

## Reproduce Locally

```bash
lake build
lake comparator --config comparator.json --paranoid
```

*(On macOS, pass `--inadvisably-no-sandbox` to `lake comparator` if bubblewrap is unavailable; on Linux, the default sandboxed comparator runs directly.)*

## References

- E. Badalov, *Prescribed Turán sign patterns for inverse Kazhdan–Lusztig polynomials of matroids*, [arXiv:2609.13417](https://arxiv.org/abs/2609.13417) (2026).
- A. L. L. Gao and M. H. Y. Xie, *The inverse Kazhdan–Lusztig polynomial of a matroid*, J. Combin. Theory Ser. B **151** (2021), 375–392, [arXiv:2007.15349](https://arxiv.org/abs/2007.15349).
- B. Elias, N. Proudfoot, and M. Wakefield, *The Kazhdan–Lusztig polynomial of a matroid*, Adv. Math. **299** (2016), 36–70, [arXiv:1412.7408](https://arxiv.org/abs/1412.7408).
- G. Bérczi, B. Coron, C. Eur, and S. Li, *Chow polynomials and chain polynomials of matroids are not log-concave*, [arXiv:2610.17135](https://arxiv.org/abs/2610.17135) (2026).

## Acknowledgments & License

Developed by Jacob (`@Jac0xb`) with AI assistance under human review and formal verification. Released under the [Apache-2.0 License](LICENSE).
