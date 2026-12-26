/-
Copyright 2026 Skyler Niedzielski.
Licensed under the Apache License, Version 2.0 (see LICENSE).
-/
module

public import Mathlib

@[expose] public section

noncomputable section

open MeasureTheory Set Real

namespace QuasiTensorCalderon3DChallenge

/-- Points of `ℝ³`, as functions `Fin 3 → ℝ`. -/
abbrev R3 := Fin 3 → ℝ

/-- The open cube `Q = (0, π)³`. -/
def cubeQ : Set R3 := Set.pi univ fun _ => Ioo 0 π

/-- The closed cube `Q̄ = [0, π]³`. -/
def cubeQc : Set R3 := Set.pi univ fun _ => Icc 0 π

/-- The interior cube `K = [a, π - a]³` carrying the coefficients. -/
def cubeK (a : ℝ) : Set R3 := Set.pi univ fun _ => Icc a (π - a)

/-- Partial derivative `∂ᵢ f`. -/
def pd (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderiv ℝ f x (Pi.single i 1)

/-- Partial derivative `∂ᵢ f` within the closed cube `Q̄`. -/
def pdW (i : Fin 3) (f : R3 → ℝ) (x : R3) : ℝ := fderivWithin ℝ f cubeQc x (Pi.single i 1)

/-- Laplacian `Δ f = ∑ᵢ ∂ᵢ∂ᵢ f`. -/
def lap (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pd i (pd i f) x

/-- Laplacian within the closed cube `Q̄`. -/
def lapW (f : R3 → ℝ) (x : R3) : ℝ := ∑ i, pdW i (pdW i f) x

/-- Sine coefficient of `w` on `Q = (0, π)³`. -/
def sineCoeff (w : R3 → ℝ) (k : Fin 3 → ℤ) : ℝ :=
  (1 / π ^ 3) * ∫ x in cubeQ, w x * ∏ i, Real.sin (k i * x i)

/-- Boundary Neumann `L²(∂Q)` squared norm `‖∂_ν f‖²_{L²(∂Q)}` summed over the 6 faces of `Q`. -/
def faceSq (f : R3 → ℝ) : ℝ :=
  ∑ i : Fin 3,
    ((∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i 0 y)) ^ 2) +
      ∫ y in Icc (0 : Fin 2 → ℝ) (fun _ => π), (pdW i f (Fin.insertNth i π y)) ^ 2)

/-- Coefficients `A₁, …, A_N`: `P k i j` is entry `(i, j)` of the coefficient of `u^(k+1)`. -/
abbrev TCoeff (N : ℕ) := Fin N → Fin 3 → Fin 3 → R3 → ℝ

/-- One admissible entry: `C³`, supported in `K`, `‖Δ f‖_{L²} ≤ M` and `‖Δ ∂ⱼ f‖_{L²} ≤ M`. -/
def TEntryOK (a M : ℝ) (f : R3 → ℝ) : Prop :=
  ContDiff ℝ 3 f ∧ tsupport f ⊆ cubeK a ∧ ∫ x, (lap f x) ^ 2 ≤ M ^ 2 ∧
    ∀ j, ∫ x, (lap (pd j f) x) ^ 2 ≤ M ^ 2

/-- Admissible class `𝒯(a, M, N)`: symmetric `3 × 3` matrices with admissible `C³` entries. -/
def TClass (a M : ℝ) (N : ℕ) (P : TCoeff N) : Prop :=
  (∀ k i j, P k i j = P k j i) ∧ ∀ k i j, TEntryOK a M (P k i j)

/-- Nonlinear flux `F_P(u)ᵢ = ∑ₖ ∑ⱼ u^(k+1) (Aₖ)ᵢⱼ ∂ⱼ u`, so the PDE is `Δ u + ∇·F_P(u) = 0`. -/
def tFlux {N : ℕ} (P : TCoeff N) (u : R3 → ℝ) (i : Fin 3) (x : R3) : ℝ :=
  ∑ k : Fin N, ∑ j : Fin 3, u x ^ (k.val + 1) * P k i j x * pdW j u x

/-- Entire harmonic `C⁴` functions (Dirichlet boundary data are their restrictions to `∂Q`). -/
def IsHarmData (v : R3 → ℝ) : Prop := ContDiff ℝ 4 v ∧ ∀ x, lap v x = 0

/-- `‖v‖_{C⁴(Q̄)} ≤ ρ`. -/
def C4Le (v : R3 → ℝ) (ρ : ℝ) : Prop :=
  ∀ x ∈ cubeQc, ∀ n ≤ 4, ‖iteratedFDeriv ℝ n v x‖ ≤ ρ

/-- `|k|₁ = ∑ᵢ |kᵢ|`. -/
def k1Norm (k : Fin 3 → ℤ) : ℝ := ∑ i, |((k i : ℤ) : ℝ)|

/-- `‖w‖_{X₂} ≤ r`: `∑_k (1 + |k|₁) |k|₁ |ŵ_k| ≤ r` (summable). -/
def X2NormLe (w : R3 → ℝ) (r : ℝ) : Prop :=
  Summable (fun k => (1 + k1Norm k) * k1Norm k * |sineCoeff w k|) ∧
    ∑' k, (1 + k1Norm k) * k1Norm k * |sineCoeff w k| ≤ r

/-- Small `C²(Q̄)` solution of `-∇·((I + ∑ u^k A_k) ∇u) = 0` in `Q`, `u = v` on `∂Q`, `‖u - v‖_{X₂} ≤ r₀`. -/
def IsSmallSolT {N : ℕ} (P : TCoeff N) (r₀ : ℝ) (v u : R3 → ℝ) : Prop :=
  ContDiffOn ℝ 2 u cubeQc ∧ (∀ x ∈ cubeQ, lapW u x + ∑ i, pdW i (tFlux P u i) x = 0) ∧
    (∀ x ∈ cubeQc \ cubeQ, u x = v x) ∧ X2NormLe (fun x => u x - v x) r₀

/-- Neumann-map proximity hypothesis: for every small datum `v` there exist small solutions `u, u'`
with `‖∂_ν u - ∂_ν u'‖_{L²(∂Q)} ≤ δ`. -/
def TNeumannClose {N : ℕ} (ρ₀ r₀ δ : ℝ) (P P' : TCoeff N) : Prop :=
  ∀ v, IsHarmData v → C4Le v ρ₀ → ∃ u u', IsSmallSolT P r₀ v u ∧ IsSmallSolT P' r₀ v u' ∧
    faceSq (fun x => u x - u' x) ≤ δ ^ 2

/-- Frobenius `L²(Q)` error `‖A₁ - A₁'‖_{L²(Q)}` where `A₁ = P 0`. -/
def a1L2Diff {N : ℕ} (P P' : TCoeff (N + 1)) : ℝ :=
  √(∑ i, ∑ j, ∫ x in cubeQ, (P 0 i j x - P' 0 i j x) ^ 2)

/-- **Theorem 1 (Quasilinear Anisotropic Tensor Calderón `O((log(1/δ))⁻³)` Stability — Theorem T):**
For `-∇·((I + ∑_{k=1}^N u^k A_k(x)) ∇u) = 0` on `Q = (0, π)³`, for any `0 < a < π / 2` and `M > 0`,
there exists a radius `r₁ > 0` (independent of `N`) such that for all `0 < ρ₀, r₀ ≤ r₁`, there exist
`C > 0` and `0 < δ₀ < 1` (all independent of `N`) such that for every `N : ℕ`, every
`P, P' ∈ 𝒯(a, M, N + 1)`, and every `0 < δ ≤ δ₀`, `TNeumannClose ρ₀ r₀ δ P P'` implies
`‖A₁ - A₁'‖_{L²(Q)} ≤ C (log(1 / δ))⁻³`. -/
theorem quasilinear_tensor_calderon_log_stability_3d
    {a M : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ ρ₀ r₀ : ℝ, 0 < ρ₀ → 0 < r₀ → ρ₀ ≤ r₁ → r₀ ≤ r₁ →
      ∃ C δ₀ : ℝ, 0 < C ∧ 0 < δ₀ ∧ δ₀ < 1 ∧
        ∀ N : ℕ, ∀ P P' : TCoeff (N + 1), TClass a M (N + 1) P → TClass a M (N + 1) P' →
        ∀ δ : ℝ, 0 < δ → δ ≤ δ₀ → TNeumannClose ρ₀ r₀ δ P P' →
          a1L2Diff P P' ≤ C * Real.log (1 / δ) ^ (-3 : ℝ) := by
  sorry

/-- **Theorem 2 (Small-Data Forward Existence & Uniqueness — Well-Defined Neumann Map):**
For any `0 < a < π / 2` and `M > 0`, there exists `r₁ > 0` such that for every `0 < r₀ ≤ r₁`,
there exists `ρ₁ > 0` (independent of `N`) such that for every `ρ₀ ≤ min ρ₁ r₁`, every `N : ℕ`,
every `P ∈ 𝒯(a, M, N)`, and every entire harmonic `v` with `‖v‖_{C⁴(Q̄)} ≤ ρ₀`, there exists a
`C²(Q̄)` small solution `u`, and any two small solutions agree identically on `Q̄`. -/
theorem quasilinear_tensor_neumann_map_wellposed_3d
    {a M : ℝ} (ha : 0 < a) (ha' : a < π / 2) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀ : ℝ, ρ₀ ≤ ρ₁ → ρ₀ ≤ r₁ →
        ∀ N : ℕ, ∀ P : TCoeff N, TClass a M N P →
        ∀ v : R3 → ℝ, IsHarmData v → C4Le v ρ₀ →
          (∃ u, IsSmallSolT P r₀ v u) ∧
          ∀ u u', IsSmallSolT P r₀ v u → IsSmallSolT P r₀ v u' → ∀ x ∈ cubeQc, u x = u' x := by
  sorry

/-- **Theorem 3 (Strong Non-Vacuity Witness — Distinct `A₁ ≠ A₁'` with `δ`-Close Neumann Maps):**
For any `0 < a < π / 2` and `M > 0`, there exists `r₁ > 0` such that for every `0 < r₀ ≤ r₁`,
there exists `ρ₁ > 0` such that for every `0 < ρ₀ ≤ min ρ₁ r₁`, every `N : ℕ`, and EVERY `δ > 0`,
there exist `P, P' ∈ 𝒯(a, M, N + 1)` with `P 0 ≠ P' 0` (`A₁ ≠ A₁'`) satisfying `TNeumannClose ρ₀ r₀ δ P P'`. -/
theorem quasilinear_tensor_distinct_pair_neumann_close_witness_3d
    {a M : ℝ} (ha : 0 < a) (ha' : a < π / 2) (hM : 0 < M) :
    ∃ r₁ : ℝ, 0 < r₁ ∧ ∀ r₀ : ℝ, 0 < r₀ → r₀ ≤ r₁ →
      ∃ ρ₁ : ℝ, 0 < ρ₁ ∧ ∀ ρ₀ : ℝ, 0 < ρ₀ → ρ₀ ≤ ρ₁ → ρ₀ ≤ r₁ →
        ∀ N : ℕ, ∀ δ : ℝ, 0 < δ →
          ∃ P P' : TCoeff (N + 1), TClass a M (N + 1) P ∧ TClass a M (N + 1) P' ∧
            P 0 ≠ P' 0 ∧ TNeumannClose ρ₀ r₀ δ P P' := by
  sorry

end QuasiTensorCalderon3DChallenge
