# 3D Quasilinear Anisotropic Tensor Calderón: `O((log(1/δ))⁻³)` Logarithmic Stability (Lean 4.36.0)

Standalone, axiom-clean, 27-module Lean 4.36.0 + Mathlib formalization of quantitative logarithmic `L²(Q)` stability for the first nonlinear symmetric `3 × 3` tensor `A₁(x)` in the 3D quasilinear divergence-form elliptic inverse boundary value problem
```text
-∇·((I + ∑_{k=1}^N u^k A_k(x)) ∇u) = 0   in Q = (0, π)³,   u|_{∂Q} = v|_{∂Q},
```
with constants `r₁`, `C`, `δ₀` **independent of `N`**:

1. **`quasilinear_tensor_calderon_log_stability_3d` (Theorem T)**: For any `0 < a < π / 2` and `M > 0`, there exists `r₁ > 0` (`r₁ = uniqRadT M`) such that for all `0 < ρ₀, r₀ ≤ r₁`, there exist `C > 0` (`C = 3 (6 κ)³ √(1 + 12 M²)` with `κ = 102 π + 1/2`) and `0 < δ₀ < 1` (all independent of `N`) such that for all `N : ℕ`, all `C³` symmetric tensor families `P, P' ∈ 𝒯(a, M, N + 1)` supported in `[a, π - a]³`, and all `0 < δ ≤ δ₀`, `δ`-close Neumann maps imply `‖A₁ - A₁'‖_{L²(Q)} ≤ C (log(1/δ))⁻³`.
2. **`quasilinear_tensor_neumann_map_wellposed_3d`**: Small-data forward `C²(Q̄)` existence AND uniqueness on `Q̄` below `r₁` (certifying that the Neumann map is genuinely well-defined).
3. **`quasilinear_tensor_distinct_pair_neumann_close_witness_3d`**: Strong non-vacuity witness — for every `δ > 0`, exhibits `P, P' ∈ 𝒯(a, M, N + 1)` with **distinct `A₁ ≠ A₁'`** satisfying `TNeumannClose ρ₀ r₀ δ P P'`.

> **Scope notes:** Linear background conductivity is fixed to the isotropic identity `I` (recovering the first nonlinear anisotropic symmetric tensor `A₁(x)` without diffeomorphism gauge obstruction; `A₂, …, A_N` are not recovered); entries are `C³` supported in `[a, π - a]³` with `‖Δ f‖_{L²}, ‖Δ ∂ⱼ f‖_{L²} ≤ M`; Dirichlet data are entire harmonic `C⁴` functions measured in `C⁴(Q̄)` and small solutions lie in the weighted Wiener-sine `r₀`-ball; in `Palomar/Challenge.lean`, `r₁ > 0`, `C > 0`, and `0 < δ₀ < 1` are existentially quantified uniformly and independently of `N` (with `r₁ = uniqRadT M` and `C = 3 (6 κ)³ √(1 + 12 M²)` supplied as explicit proof witnesses).

## Verification

```bash
python3 check.py
lake build Palomar.Challenge
```
