/-
  DualSmale/PolynomialBridge.lean

  General all-degree (n >= 2) Mathlib4 Fundamental Theorem of Algebra (`Complex.isAlgClosed`)
  polynomial bridge connecting arbitrary complex polynomials `P : ℂ[X]` satisfying
  `P.natDegree = n`, `P.eval 0 = 0`, and `(derivative P).eval 0 = 1` directly to the
  inverse-critical-point representation `polyFromInvCrits n w`, and exporting all
  headline all-degree theorems of `DualSmale` stated literally on `P : ℂ[X]`:
    - `DualSmale.exists_invCrits_representation` (all `n ≥ 2`)
    - `DualSmale.dual_smale_supporting_half_plane_polynomial` (Theorem 1 on `P : ℂ[X]`)
    - `DualSmale.dual_smale_zero_free_disk_polynomial` (Theorem 2A on `P : ℂ[X]`)
    - `DualSmale.dual_smale_gws_critical_value_bound_polynomial` (Theorem 2 on `P : ℂ[X]`)
    - `DualSmale.dual_smale_bounded_spread_polynomial` (Corollary 2.1 on `P : ℂ[X]`)
    - `DualSmale.dual_smale_equal_modulus_polynomial` (Corollary 2.2 on `P : ℂ[X]`)
    - `DualSmale.dual_smale_isolated_critical_point_polynomial` (Theorem 3 on `P : ℂ[X]`)
-/

import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Basic
import DualSmale.PolynomialReduction
import DualSmale.HalfPlaneTheorem
import DualSmale.UnivalentCriticalValue
import DualSmale.IsolatedAndLocal

open scoped BigOperators
open Polynomial Complex

namespace DualSmale

/-- In characteristic zero (`ℂ`), two polynomials with equal derivatives and equal values at `0`
    are identically equal. -/
theorem eq_of_derivative_eq_of_eval_zero (A B : ℂ[X])
    (hderiv : derivative A = derivative B)
    (heval0 : A.eval 0 = B.eval 0) : A = B := by
  ext k
  cases k with
  | zero =>
    simpa [Polynomial.coeff_zero_eq_eval_zero] using heval0
  | succ m =>
    have hcoeff := congrArg (fun p : ℂ[X] => p.coeff m) hderiv
    simp only [Polynomial.coeff_derivative] at hcoeff
    have hm : ((m + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero m)
    exact mul_right_cancel₀ hm (by simpa [Nat.cast_add, Nat.cast_one] using hcoeff)

/-- For any `P : ℂ[X]` with `P.natDegree = n ≥ 1`, `(derivative P).natDegree = n - 1`. -/
theorem natDegree_derivative_eq_sub_one {n : ℕ} (hn : 1 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n) : (derivative P).natDegree = n - 1 := by
  have hle : (derivative P).natDegree ≤ n - 1 := by
    calc (derivative P).natDegree ≤ P.natDegree - 1 := Polynomial.natDegree_derivative_le P
      _ = n - 1 := by rw [hdeg]
  have hne : (derivative P).coeff (n - 1) ≠ 0 := by
    rw [Polynomial.coeff_derivative]
    have hsub : (n - 1) + 1 = n := Nat.sub_add_cancel hn
    rw [hsub]
    have hlc : P.coeff n ≠ 0 := by
      rw [← hdeg]
      apply Polynomial.leadingCoeff_ne_zero.mpr
      intro h0
      rw [h0, Polynomial.natDegree_zero] at hdeg
      omega
    have hn0 : ((n - 1 : ℕ) : ℂ) + 1 ≠ 0 := by
      exact_mod_cast Nat.succ_ne_zero (n - 1)
    exact mul_ne_zero hlc hn0
  have hge : n - 1 ≤ (derivative P).natDegree := Polynomial.le_natDegree_of_ne_zero hne
  omega

/-- **General All-Degree (`n ≥ 2`) Fundamental Theorem of Algebra Bridge**:
    Every polynomial `P : ℂ[X]` of degree `n ≥ 2` normalized by `P(0) = 0` and `P'(0) = 1`
    admits an explicit `(n - 1)`-tuple of nonzero inverse critical points `w : Fin (n - 1) → ℂ`
    such that `P = polyFromInvCrits n w`. -/
theorem exists_invCrits_representation {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1) :
    ∃ w : Fin (n - 1) → ℂ, (∀ j, w j ≠ 0) ∧ P = polyFromInvCrits n w := by
  set Q : ℂ[X] := derivative P
  have hQdeg : Q.natDegree = n - 1 := natDegree_derivative_eq_sub_one (by omega) P hdeg
  have hQne : Q ≠ 0 := by
    intro h0
    rw [h0, Polynomial.eval_zero] at hP'0
    exact zero_ne_one hP'0
  have hsplits : Q.Splits := IsAlgClosed.splits Q
  have hcard : Q.roots.card = n - 1 := by
    rw [Polynomial.Splits.natDegree_eq_card_roots hsplits |>.symm, hQdeg]
  have hQ_fac : Q = C Q.leadingCoeff * (Q.roots.map (fun a => X - C a)).prod :=
    (Polynomial.C_leadingCoeff_mul_prod_multiset_X_sub_C (by rw [hcard, hQdeg])).symm
  let L : List ℂ := Q.roots.toList
  have hL_len : L.length = n - 1 := by
    simp [L, hcard]
  have hL_coe : (L : Multiset ℂ) = Q.roots := Multiset.coe_toList Q.roots
  let ζ : Fin (n - 1) → ℂ := fun k => L.get (Fin.cast hL_len.symm k)
  have hζ_ne : ∀ k : Fin (n - 1), ζ k ≠ 0 := by
    intro k h0
    have hmemL : ζ k ∈ L := List.get_mem L (Fin.cast hL_len.symm k)
    have hmemR : ζ k ∈ Q.roots := by rw [← hL_coe]; exact Multiset.mem_coe.mpr hmemL
    have hroot : Q.eval (ζ k) = 0 := (Polynomial.mem_roots hQne).mp hmemR
    rw [h0] at hroot
    exact one_ne_zero (hP'0.symm.trans hroot)
  let w : Fin (n - 1) → ℂ := fun k => (ζ k)⁻¹
  have hw_ne : ∀ k : Fin (n - 1), w k ≠ 0 := fun k => inv_ne_zero (hζ_ne k)
  have hQ_eval_prod : ∀ z : ℂ, Q.eval z = Q.leadingCoeff * ∏ k : Fin (n - 1), (z - ζ k) := by
    intro z
    conv_lhs => rw [hQ_fac]
    rw [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_multiset_prod, Multiset.map_map]
    congr 1
    rw [← hL_coe]
    have h1 : (Multiset.map (Polynomial.eval z ∘ fun a : ℂ => X - C a) (L : Multiset ℂ)).prod =
        (L.map (fun a : ℂ => z - a)).prod := by
      rw [Multiset.map_coe, Multiset.prod_coe]
      congr 1
      apply List.map_congr_left
      intro a _
      simp
    rw [h1, ← List.prod_ofFn]
    have hlist : L.map (fun a : ℂ => z - a) = List.ofFn (fun k : Fin (n - 1) => z - ζ k) := by
      apply List.ext_getElem
      · simp [hL_len]
      · intro i hi1 hi2
        simp [ζ]
    rw [hlist]
  have h0_prod : Q.leadingCoeff * ∏ k : Fin (n - 1), (-ζ k) = 1 := by
    have := hQ_eval_prod 0
    simpa [hP'0] using this.symm
  have hQ_eval_w : ∀ z : ℂ, Q.eval z = ∏ k : Fin (n - 1), (1 - w k * z) := by
    intro z
    have hlc : Q.leadingCoeff = (∏ k : Fin (n - 1), (-ζ k))⁻¹ :=
      eq_inv_of_mul_eq_one_left h0_prod
    rw [hQ_eval_prod z, hlc, inv_mul_eq_div, ← Finset.prod_div_distrib]
    apply Finset.prod_congr rfl
    intro k _
    have hk : ζ k ≠ 0 := hζ_ne k
    dsimp only [w]
    field_simp [hk]
    ring
  have hderiv_eq : derivative P = derivative (polyFromInvCrits n w) := by
    apply Polynomial.funext
    intro z
    change Q.eval z = (derivative (polyFromInvCrits n w)).eval z
    rw [hQ_eval_w z, prod_one_sub_eq_sum_elemSym, derivative_polyFromInvCrits]
    have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel (by omega)
    rw [hnn]
    have heval_sum : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) w m) * X ^ m).eval z =
        ∑ m ∈ Finset.range n, (-1 : ℂ) ^ m * elemSym (n - 1) w m * z ^ m := by
      change (Polynomial.evalRingHom z) _ = _
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro m _
      simp
    exact heval_sum.symm
  refine ⟨w, hw_ne, eq_of_derivative_eq_of_eval_zero P (polyFromInvCrits n w) hderiv_eq ?_⟩
  rw [hP0, polyFromInvCrits_eval_zero]

/-- Explicit closed form of `polyFromInvCrits n (fun _ => c)` when all critical points coincide:
    `P_c(z) = (1 - (1 - c * z)^n) / (n * c)`. -/
theorem polyFromInvCrits_const_eval {n : ℕ} (hn : 1 ≤ n) (c : ℂ) (hc : c ≠ 0) (z : ℂ) :
    (polyFromInvCrits n (fun _ => c)).eval z = (1 - (1 - c * z) ^ n) / ((n : ℂ) * c) := by
  let R : ℂ[X] := C (((n : ℂ) * c)⁻¹) * (1 - (1 - C c * X) ^ n)
  have hR0 : R.eval 0 = 0 := by simp [R]
  have hRderiv : derivative R = derivative (polyFromInvCrits n (fun _ => c)) := by
    apply Polynomial.funext
    intro t
    have h1 : (derivative R).eval t = (1 - c * t) ^ (n - 1) := by
      have hd : derivative R = C (((n : ℂ) * c)⁻¹) * (C (n : ℂ) * (1 - C c * X) ^ (n - 1) * C c) := by
        dsimp only [R]
        rw [derivative_mul, derivative_C, zero_mul, zero_add,
            derivative_sub, derivative_one, zero_sub, derivative_pow]
        have hd2 : derivative (1 - C c * X) = -C c := by
          rw [derivative_sub, derivative_one, derivative_mul, derivative_C, zero_mul, zero_add,
              derivative_X, mul_one, zero_sub]
        rw [hd2]
        ring
      rw [hd]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [eval_mul, eval_C, eval_pow, eval_sub, eval_one, eval_X]
      field_simp [hn0, hc]
    have h2 : (derivative (polyFromInvCrits n (fun _ => c))).eval t = (1 - c * t) ^ (n - 1) := by
      rw [derivative_polyFromInvCrits]
      have hev : (∑ m ∈ Finset.range n, C ((-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m) * X ^ m).eval t =
          ∑ m ∈ Finset.range ((n - 1) + 1), (-1 : ℂ) ^ m * elemSym (n - 1) (fun _ => c) m * t ^ m := by
        have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
        rw [hnn]
        change (Polynomial.evalRingHom t) _ = _
        rw [map_sum]
        apply Finset.sum_congr rfl
        intro m _; simp
      rw [hev, ← prod_one_sub_eq_sum_elemSym]
      simp
    rw [h1, h2]
  have hPeq : polyFromInvCrits n (fun _ => c) = R :=
    eq_of_derivative_eq_of_eval_zero _ _ hRderiv.symm (by rw [polyFromInvCrits_eval_zero, hR0])
  rw [hPeq]
  simp only [R, eval_mul, eval_C, eval_sub, eval_one, eval_pow, eval_X]
  rw [div_eq_inv_mul]

/-- Factored derivative evaluation for `polyFromInvCrits`. -/
lemma derivative_polyFromInvCrits_eval_eq_prod {n : ℕ} (hn : 1 ≤ n)
    (w : Fin (n - 1) → ℂ) (z : ℂ) :
    (derivative (polyFromInvCrits n w)).eval z = ∏ k : Fin (n - 1), (1 - w k * z) := by
  rw [derivative_polyFromInvCrits, prod_one_sub_eq_sum_elemSym]
  have hnn : (n - 1) + 1 = n := Nat.sub_add_cancel hn
  rw [hnn]
  change (Polynomial.evalRingHom z) _ = _
  rw [map_sum]
  apply Finset.sum_congr rfl
  intro m _
  simp

/-- Factored polynomial form of `derivative (polyFromInvCrits n w)`. -/
lemma derivative_polyFromInvCrits_eq_prod {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ) :
    derivative (polyFromInvCrits n w) = ∏ k : Fin (n - 1), (1 - C (w k) * X) := by
  apply Polynomial.funext
  intro z
  rw [derivative_polyFromInvCrits_eval_eq_prod hn w z]
  change _ = (Polynomial.evalRingHom z) (∏ k : Fin (n - 1), (1 - C (w k) * X))
  rw [map_prod]
  apply Finset.prod_congr rfl
  intro k _
  simp

/-- Critical points of `polyFromInvCrits n w` (with all `w k ≠ 0`) are precisely `(w k)⁻¹`. -/
lemma is_crit_polyFromInvCrits_iff {n : ℕ} (hn : 1 ≤ n) (w : Fin (n - 1) → ℂ)
    (hw : ∀ k, w k ≠ 0) (ζ : ℂ) :
    (derivative (polyFromInvCrits n w)).eval ζ = 0 ↔ ∃ k : Fin (n - 1), ζ = (w k)⁻¹ := by
  rw [derivative_polyFromInvCrits_eval_eq_prod hn w ζ, Finset.prod_eq_zero_iff]
  constructor
  · rintro ⟨k, _, hk⟩
    refine ⟨k, eq_inv_of_mul_eq_one_right ?_⟩
    linear_combination -hk
  · rintro ⟨k, rfl⟩
    exact ⟨k, Finset.mem_univ k, by rw [mul_inv_cancel₀ (hw k), sub_self]⟩

/-- Permuting inverse critical points leaves `polyFromInvCrits n w` unchanged. -/
lemma polyFromInvCrits_comp_equiv {n : ℕ} (w : Fin (n - 1) → ℂ) (σ : Equiv.Perm (Fin (n - 1))) :
    polyFromInvCrits n (fun k => w (σ k)) = polyFromInvCrits n w := by
  unfold polyFromInvCrits
  apply Finset.sum_congr rfl
  intro m _
  rw [elemSym_comp_equiv]

/-- Rescaling all inverse critical points by a nonzero scalar preserves `dualSmaleQuotient`. -/
lemma dualSmaleQuotient_scale {n : ℕ} (w : Fin (n - 1) → ℂ) (j : Fin (n - 1))
    {c : ℂ} (hc : c ≠ 0) :
    dualSmaleQuotient n (fun k => c * w k) j = dualSmaleQuotient n w j := by
  unfold dualSmaleQuotient
  apply Finset.sum_congr rfl
  intro m _
  congr 1
  have hfun : (fun k => c * w k / (c * w j)) = (fun k => w k / w j) := by
    ext k; exact mul_div_mul_left (w k) (w j) hc
  rw [hfun]

/-- Geometric equivalence: `Re(ζ / ζ₀) ≥ 1 ↔ ‖ζ₀ / ζ - 1 / 2‖ ≤ 1 / 2` for nonzero `ζ, ζ₀`. -/
lemma norm_div_sub_half_le_iff_re_ge_one {ζ₀ ζ : ℂ} (hζ₀ : ζ₀ ≠ 0) (hζ : ζ ≠ 0) :
    ‖ζ₀ / ζ - (1 / 2 : ℂ)‖ ≤ 1 / 2 ↔ 1 ≤ (ζ / ζ₀).re := by
  set z : ℂ := ζ₀ / ζ
  have hz : z ≠ 0 := div_ne_zero hζ₀ hζ
  have hinv : ζ / ζ₀ = z⁻¹ := by dsimp [z]; rw [inv_div]
  rw [hinv, Complex.inv_re]
  have hns_pos : 0 < Complex.normSq z := Complex.normSq_pos.mpr hz
  have hns_eq : Complex.normSq (z - (1 / 2 : ℂ)) = Complex.normSq z - z.re + 1 / 4 := by
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im]
    norm_num
    ring
  constructor
  · intro hle
    have hsq : ‖z - (1 / 2 : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by nlinarith [norm_nonneg (z - (1 / 2 : ℂ))]
    rw [← Complex.normSq_eq_norm_sq, hns_eq] at hsq
    rw [one_le_div hns_pos]
    linarith
  · intro hre
    rw [one_le_div hns_pos] at hre
    have hsq : ‖z - (1 / 2 : ℂ)‖ ^ 2 ≤ (1 / 2 : ℝ) ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, hns_eq]
      linarith
    nlinarith [norm_nonneg (z - (1 / 2 : ℂ))]

/-- If `ζ₀` is a simple critical point (`P'(ζ₀) = 0` and `P''(ζ₀) ≠ 0`) of `polyFromInvCrits n w`,
    then the index `j₀` with `ζ₀ = (w j₀)⁻¹` is unique among `Fin (n - 1)`. -/
lemma unique_index_of_second_deriv_ne_zero {n : ℕ} (hn : 2 ≤ n) (w : Fin (n - 1) → ℂ)
    (hw : ∀ k, w k ≠ 0) (j₀ : Fin (n - 1))
    (hP'' : (derivative (derivative (polyFromInvCrits n w))).eval (w j₀)⁻¹ ≠ 0) :
    ∀ k : Fin (n - 1), k ≠ j₀ → w k ≠ w j₀ := by
  intro k hkj hwk
  apply hP''
  have hprod := derivative_polyFromInvCrits_eq_prod (by omega : 1 ≤ n) w
  have hj₀_mem : j₀ ∈ (Finset.univ : Finset (Fin (n - 1))) := Finset.mem_univ j₀
  have hk_mem : k ∈ Finset.univ.erase j₀ := Finset.mem_erase.mpr ⟨hkj, Finset.mem_univ k⟩
  set R : ℂ[X] := ∏ i ∈ (Finset.univ.erase j₀).erase k, (1 - C (w i) * X)
  have hfac : derivative (polyFromInvCrits n w) = (1 - C (w j₀) * X) * ((1 - C (w j₀) * X) * R) := by
    rw [hprod, ← Finset.mul_prod_erase Finset.univ _ hj₀_mem,
      ← Finset.mul_prod_erase (Finset.univ.erase j₀) _ hk_mem, hwk]
  rw [hfac, derivative_mul, derivative_mul]
  simp only [eval_add, eval_mul, eval_sub, eval_one, eval_C, eval_X]
  rw [mul_inv_cancel₀ (hw j₀), sub_self]
  ring

/-- **LITERAL `P : ℂ[X]` THEOREM 1 (Supporting Half-Plane Exact `1/n` Theorem + Strict Uniqueness)**:
    For EVERY degree `n ≥ 2`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`,
    `P'(0) = 1`, and ANY critical point `ζ₀` (`P'(ζ₀) = 0`) such that every critical point `ζ`
    satisfies `Re(ζ / ζ₀) ≥ 1`:
      1. `1 / n ≤ ‖P(ζ₀) / ζ₀‖`, and
      2. for `n ≥ 3`, either strictly `1 / n < ‖P(ζ₀) / ζ₀‖` or `P` is the unique extremal
         polynomial `P(z) = (1 - (1 - ζ₀⁻¹ * z)^n) / (n * ζ₀⁻¹)`. -/
theorem dual_smale_supporting_half_plane_polynomial {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {ζ₀ : ℂ} (hcrit₀ : (derivative P).eval ζ₀ = 0)
    (hhalf : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → 1 ≤ (ζ / ζ₀).re) :
    1 / (n : ℝ) ≤ ‖P.eval ζ₀ / ζ₀‖ ∧
      (3 ≤ n →
        (1 / (n : ℝ) < ‖P.eval ζ₀ / ζ₀‖) ∨
        (∀ z : ℂ, P.eval z = (1 - (1 - ζ₀⁻¹ * z) ^ n) / ((n : ℂ) * ζ₀⁻¹))) := by
  have hζ₀_ne : ζ₀ ≠ 0 := by
    intro h0; rw [h0] at hcrit₀; exact one_ne_zero (hP'0.symm.trans hcrit₀)
  rcases exists_invCrits_representation hn P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  rw [hP] at hcrit₀
  rcases (is_crit_polyFromInvCrits_iff (by omega) w hw ζ₀).mp hcrit₀ with ⟨j₀, rfl⟩
  set σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j₀ ⟨n - 2, by omega⟩
  set w' : Fin (n - 1) → ℂ := fun k => w (σ k)
  have hP' : P = polyFromInvCrits n w' := by
    rw [hP]; exact (polyFromInvCrits_comp_equiv w σ).symm
  have hw'last : w' ⟨n - 2, by omega⟩ = w j₀ := by simp [w', σ]
  set u : Fin (n - 1) → ℂ := fun k => (w j₀)⁻¹ * w' k
  have hulast : u ⟨n - 2, by omega⟩ = 1 := by
    dsimp [u]; rw [hw'last, inv_mul_cancel₀ (hw j₀)]
  have hudisk : ∀ i : Fin (n - 2), ‖u ⟨i.val, by omega⟩ - (1 / 2 : ℂ)‖ ≤ 1 / 2 := by
    intro i
    set k : Fin (n - 1) := σ ⟨i.val, by omega⟩
    have hcritk : (derivative P).eval (w k)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w k (hw k)
    have hre := hhalf (w k)⁻¹ hcritk
    have hdisk := (norm_div_sub_half_le_iff_re_ge_one (inv_ne_zero (hw j₀)) (inv_ne_zero (hw k))).mpr hre
    have heq : (w j₀)⁻¹ / (w k)⁻¹ = u ⟨i.val, by omega⟩ := by
      dsimp [u, w', k]; rw [div_inv_eq_mul]
    rwa [heq] at hdisk
  have hmain := dual_smale_supporting_half_plane_poly hn u hulast hudisk
  have hquot_eq : P.eval (w j₀)⁻¹ / (w j₀)⁻¹ = dualSmaleQuotient n u ⟨n - 2, by omega⟩ := by
    calc P.eval (w j₀)⁻¹ / (w j₀)⁻¹
        = (polyFromInvCrits n w').eval (w' ⟨n - 2, by omega⟩)⁻¹ / (w' ⟨n - 2, by omega⟩)⁻¹ := by
            rw [hw'last]
            exact congrArg (fun Q : ℂ[X] => Q.eval (w j₀)⁻¹ / (w j₀)⁻¹) hP'
      _ = dualSmaleQuotient n w' ⟨n - 2, by omega⟩ :=
            eval_div_eq_dualSmaleQuotient w' ⟨n - 2, by omega⟩ (by rw [hw'last]; exact hw j₀)
      _ = dualSmaleQuotient n u ⟨n - 2, by omega⟩ :=
            (dualSmaleQuotient_scale w' ⟨n - 2, by omega⟩ (inv_ne_zero (hw j₀))).symm
  rw [hquot_eq]
  refine ⟨hmain.1, fun hn3 => ?_⟩
  by_cases hex : ∃ i : Fin (n - 2), u ⟨i.val, by omega⟩ ≠ 1
  · left; exact hmain.2 hn3 hex
  · right
    push Not at hex
    have hw'_const : w' = fun _ : Fin (n - 1) => w j₀ := by
      ext k
      by_cases hk : k.val = n - 2
      · have hkeq : k = ⟨n - 2, by omega⟩ := Fin.ext hk
        rw [hkeq, hw'last]
      · have hklt : k.val < n - 2 := by omega
        have hu1 := hex ⟨k.val, hklt⟩
        dsimp [u] at hu1
        have h1 : (w j₀)⁻¹ * w' k = 1 := hu1
        calc w' k = w j₀ * ((w j₀)⁻¹ * w' k) := by rw [← mul_assoc, mul_inv_cancel₀ (hw j₀), one_mul]
          _ = w j₀ * 1 := by rw [h1]
          _ = w j₀ := mul_one _
    intro z
    rw [hP', hw'_const, inv_inv]
    exact polyFromInvCrits_const_eval (by omega) (w j₀) (hw j₀) z

/-- **LITERAL `P : ℂ[X]` THEOREM 2A (Sharp Zero-Free Disk)**:
    For EVERY `n ≥ 2`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`,
    if all critical points satisfy `r_min ≤ ‖ζ‖` (`r_min > 0`), then `P` has no nonzero root inside
    `‖z‖ < 2 * sin (π / n) * r_min`. -/
theorem dual_smale_zero_free_disk_polynomial {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {r_min : ℝ} (hr : 0 < r_min)
    (hcrit : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → r_min ≤ ‖ζ‖)
    {z : ℂ} (hz0 : z ≠ 0) (hz : ‖z‖ < 2 * Real.sin (Real.pi / (n : ℝ)) * r_min) :
    P.eval z ≠ 0 := by
  rcases exists_invCrits_representation hn P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  have hw_ub : ∀ k : Fin (n - 1), ‖w k‖ ≤ 1 / r_min := by
    intro k
    have hcr : (derivative P).eval (w k)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w k (hw k)
    have hge := hcrit (w k)⁻¹ hcr
    rw [norm_inv] at hge
    have hwpos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
    rw [le_div_iff₀ hr]
    calc ‖w k‖ * r_min ≤ ‖w k‖ * ‖w k‖⁻¹ := mul_le_mul_of_nonneg_left hge (le_of_lt hwpos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hwpos)
  rw [hP]
  exact dual_smale_zero_free_disk hn w hr hw_ub hz0 hz

/-- **LITERAL `P : ℂ[X]` THEOREM 2 (All-`n` GWS Critical-Value Lower Bound — 98% of `r_min / n`)**:
    For EVERY `n ≥ 2`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`,
    if all critical points satisfy `r_min ≤ ‖ζ‖` (`r_min > 0`), then there exists a nonzero critical
    point `ζ` with `(49 / (50 * n)) * r_min ≤ ‖P(ζ)‖`. -/
theorem dual_smale_gws_critical_value_bound_polynomial {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {r_min : ℝ} (hr : 0 < r_min)
    (hcrit : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → r_min ≤ ‖ζ‖) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ (49 / (50 * (n : ℝ))) * r_min ≤ ‖P.eval ζ‖ := by
  rcases exists_invCrits_representation hn P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  have hw_ub : ∀ k : Fin (n - 1), ‖w k‖ ≤ 1 / r_min := by
    intro k
    have hcr : (derivative P).eval (w k)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w k (hw k)
    have hge := hcrit (w k)⁻¹ hcr
    rw [norm_inv] at hge
    have hwpos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
    rw [le_div_iff₀ hr]
    calc ‖w k‖ * r_min ≤ ‖w k‖ * ‖w k‖⁻¹ := mul_le_mul_of_nonneg_left hge (le_of_lt hwpos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hwpos)
  rcases dual_smale_gws_critical_value_bound hn w hw hr hw_ub with ⟨j, hj⟩
  refine ⟨(w j)⁻¹, inv_ne_zero (hw j), ?_, ?_⟩
  · rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
  · rwa [hP]

/-- **LITERAL `P : ℂ[X]` COROLLARY 2.1 (Bounded-Spread Dual Smale Bound for All `n ≥ 2`)**:
    For EVERY `n ≥ 2`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`,
    if all critical points satisfy `r_min ≤ ‖ζ‖ ≤ r_max` (`0 < r_min`, `0 < r_max`), then there
    exists a nonzero critical point `ζ` with `49 / (50 * (r_max / r_min) * n) ≤ ‖P(ζ) / ζ‖`. -/
theorem dual_smale_bounded_spread_polynomial {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {r_min r_max : ℝ} (hr_min : 0 < r_min) (hr_max : 0 < r_max)
    (hcrit : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → r_min ≤ ‖ζ‖ ∧ ‖ζ‖ ≤ r_max) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧
      49 / (50 * (r_max / r_min) * (n : ℝ)) ≤ ‖P.eval ζ / ζ‖ := by
  rcases exists_invCrits_representation hn P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  have hw_ub : ∀ k : Fin (n - 1), ‖w k‖ ≤ 1 / r_min := by
    intro k
    have hge := (hcrit (w k)⁻¹ (by rw [hP]; exact is_critical_point_inv (by omega) w k (hw k))).1
    rw [norm_inv] at hge
    have hwpos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
    rw [le_div_iff₀ hr_min]
    calc ‖w k‖ * r_min ≤ ‖w k‖ * ‖w k‖⁻¹ := mul_le_mul_of_nonneg_left hge (le_of_lt hwpos)
      _ = 1 := mul_inv_cancel₀ (ne_of_gt hwpos)
  have hw_lb : ∀ k : Fin (n - 1), 1 / r_max ≤ ‖w k‖ := by
    intro k
    have hle := (hcrit (w k)⁻¹ (by rw [hP]; exact is_critical_point_inv (by omega) w k (hw k))).2
    rw [norm_inv] at hle
    rw [div_le_iff₀ hr_max, mul_comm]
    exact (inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (hw k))).mp hle
  rcases dual_smale_bounded_spread hn w hr_min hr_max hw_ub hw_lb with ⟨j, hj⟩
  refine ⟨(w j)⁻¹, inv_ne_zero (hw j), ?_, ?_⟩
  · rw [hP]; exact is_critical_point_inv (by omega) w j (hw j)
  · rw [hP, eval_div_eq_dualSmaleQuotient w j (hw j)]; exact hj

/-- **LITERAL `P : ℂ[X]` COROLLARY 2.2 (Equal-Modulus Dual Smale to 98% for All `n ≥ 2`)**:
    For EVERY `n ≥ 2`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`,
    if all critical points lie on the circle `‖ζ‖ = R` (`R > 0`), then there exists a nonzero
    critical point `ζ` with `49 / (50 * n) ≤ ‖P(ζ) / ζ‖`. -/
theorem dual_smale_equal_modulus_polynomial {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {R : ℝ} (hR : 0 < R)
    (heq : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ‖ = R) :
    ∃ ζ : ℂ, ζ ≠ 0 ∧ (derivative P).eval ζ = 0 ∧ 49 / (50 * (n : ℝ)) ≤ ‖P.eval ζ / ζ‖ := by
  rcases dual_smale_bounded_spread_polynomial hn P hdeg hP0 hP'0 hR hR
      (fun ζ hζ => ⟨le_of_eq (heq ζ hζ).symm, le_of_eq (heq ζ hζ)⟩) with ⟨ζ, hζ0, hcrit, hbd⟩
  rw [div_self (ne_of_gt hR), mul_one] at hbd
  exact ⟨ζ, hζ0, hcrit, hbd⟩

/-- **LITERAL `P : ℂ[X]` THEOREM 3 (Isolated Minimal Critical Point Theorem — All `n ≥ 2`)**:
    For EVERY `n ≥ 2`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`, `P'(0) = 1`,
    and ANY simple critical point `ζ₀` (`P'(ζ₀) = 0`, `P''(ζ₀) ≠ 0`) such that every other
    critical point `ζ ≠ ζ₀` satisfies `n * ‖ζ₀‖ ≤ ‖ζ‖`:
      `5 / 18 < ‖P(ζ₀) / ζ₀‖`, `1 / n ≤ ‖P(ζ₀) / ζ₀‖`, and strictly `1 / n < ‖P(ζ₀) / ζ₀‖` for `n ≥ 3`. -/
theorem dual_smale_isolated_critical_point_polynomial {n : ℕ} (hn : 2 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {ζ₀ : ℂ} (hcrit₀ : (derivative P).eval ζ₀ = 0)
    (hsimple : (derivative (derivative P)).eval ζ₀ ≠ 0)
    (hiso : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ζ ≠ ζ₀ → (n : ℝ) * ‖ζ₀‖ ≤ ‖ζ‖) :
    5 / 18 < ‖P.eval ζ₀ / ζ₀‖ ∧ 1 / (n : ℝ) ≤ ‖P.eval ζ₀ / ζ₀‖ ∧
      (3 ≤ n → 1 / (n : ℝ) < ‖P.eval ζ₀ / ζ₀‖) := by
  rcases exists_invCrits_representation hn P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  rw [hP] at hcrit₀ hsimple
  rcases (is_crit_polyFromInvCrits_iff (by omega) w hw ζ₀).mp hcrit₀ with ⟨j₀, rfl⟩
  have huniq := unique_index_of_second_deriv_ne_zero hn w hw j₀ hsimple
  set σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j₀ ⟨n - 2, by omega⟩
  set w' : Fin (n - 1) → ℂ := fun k => w (σ k)
  have hP' : P = polyFromInvCrits n w' := by
    rw [hP]; exact (polyFromInvCrits_comp_equiv w σ).symm
  have hw'last : w' ⟨n - 2, by omega⟩ = w j₀ := by simp [w', σ]
  set u : Fin (n - 1) → ℂ := fun k => (w j₀)⁻¹ * w' k
  have hulast : u ⟨n - 2, by omega⟩ = 1 := by
    dsimp [u]; rw [hw'last, inv_mul_cancel₀ (hw j₀)]
  have hu_iso : ∀ i : Fin (n - 2), ‖u ⟨i.val, by omega⟩‖ ≤ 1 / (n : ℝ) := by
    intro i
    set k : Fin (n - 1) := σ ⟨i.val, by omega⟩
    have hkj : k ≠ j₀ := by
      intro hEq
      have h1 : σ ⟨i.val, by omega⟩ = σ ⟨n - 2, by omega⟩ := by
        simpa [k, σ] using hEq
      have h2 := σ.injective h1
      have h3 := congrArg Fin.val h2
      dsimp only at h3
      omega
    have hwk_ne : w k ≠ w j₀ := huniq k hkj
    have hinv_ne : (w k)⁻¹ ≠ (w j₀)⁻¹ := fun h => hwk_ne (inv_injective h)
    have hcritk : (derivative P).eval (w k)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w k (hw k)
    have hle := hiso (w k)⁻¹ hcritk hinv_ne
    rw [norm_inv, norm_inv] at hle
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have hwk_pos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
    have hwj_pos : 0 < ‖w j₀‖ := norm_pos_iff.mpr (hw j₀)
    dsimp [u, w', k]
    rw [norm_mul, norm_inv]
    have hstep : (n : ℝ) * ‖w k‖ ≤ ‖w j₀‖ := by
      have h1 : (n : ℝ) * ‖w j₀‖⁻¹ ≤ ‖w k‖⁻¹ := hle
      have h2 : (n : ℝ) * ‖w j₀‖⁻¹ * (‖w j₀‖ * ‖w k‖) ≤ ‖w k‖⁻¹ * (‖w j₀‖ * ‖w k‖) :=
        mul_le_mul_of_nonneg_right h1 (by positivity)
      have hL : (n : ℝ) * ‖w j₀‖⁻¹ * (‖w j₀‖ * ‖w k‖) = (n : ℝ) * ‖w k‖ := by
        field_simp [ne_of_gt hwj_pos]
      have hR : ‖w k‖⁻¹ * (‖w j₀‖ * ‖w k‖) = ‖w j₀‖ := by
        field_simp [ne_of_gt hwk_pos]
      linarith
    rw [le_div_iff₀ hn_pos]
    calc ‖w j₀‖⁻¹ * ‖w k‖ * (n : ℝ) = ‖w j₀‖⁻¹ * ((n : ℝ) * ‖w k‖) := by ring
      _ ≤ ‖w j₀‖⁻¹ * ‖w j₀‖ := mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hwj_pos)
  have hmain := dual_smale_isolated_critical_point_poly hn u hulast hu_iso
  have hquot_eq : P.eval (w j₀)⁻¹ / (w j₀)⁻¹ = dualSmaleQuotient n u ⟨n - 2, by omega⟩ := by
    calc P.eval (w j₀)⁻¹ / (w j₀)⁻¹
        = (polyFromInvCrits n w').eval (w' ⟨n - 2, by omega⟩)⁻¹ / (w' ⟨n - 2, by omega⟩)⁻¹ := by
            rw [hw'last]
            exact congrArg (fun Q : ℂ[X] => Q.eval (w j₀)⁻¹ / (w j₀)⁻¹) hP'
      _ = dualSmaleQuotient n w' ⟨n - 2, by omega⟩ :=
            eval_div_eq_dualSmaleQuotient w' ⟨n - 2, by omega⟩ (by rw [hw'last]; exact hw j₀)
      _ = dualSmaleQuotient n u ⟨n - 2, by omega⟩ :=
            (dualSmaleQuotient_scale w' ⟨n - 2, by omega⟩ (inv_ne_zero (hw j₀))).symm
  rw [hquot_eq]
  exact hmain

/-- **LITERAL `P : ℂ[X]` THEOREM 4 (Strict Local Minimum Around Extremal Polynomial — All `n ≥ 3`)**:
    For EVERY degree `n ≥ 3`, EVERY polynomial `P : ℂ[X]` with `P.natDegree = n`, `P(0) = 0`,
    `P'(0) = 1`, and ANY minimal-modulus critical point `ζ₀` (`P'(ζ₀) = 0`, `∀ ζ, P'(ζ) = 0 → ‖ζ₀‖ ≤ ‖ζ‖`)
    whose remaining critical points lie within the explicit neighborhood `‖ζ₀ / ζ - 1‖ ≤ 1 / (8 * n^4)`:
      1. `1 / n ≤ ‖P(ζ₀) / ζ₀‖`, and
      2. either strictly `1 / n < ‖P(ζ₀) / ζ₀‖` or `P` is the unique extremal polynomial
         `P(z) = (1 - (1 - ζ₀⁻¹ * z)^n) / (n * ζ₀⁻¹)`. -/
theorem dual_smale_strict_local_minimum_polynomial {n : ℕ} (hn : 3 ≤ n) (P : ℂ[X])
    (hdeg : P.natDegree = n)
    (hP0 : P.eval 0 = 0)
    (hP'0 : (derivative P).eval 0 = 1)
    {ζ₀ : ℂ} (hcrit₀ : (derivative P).eval ζ₀ = 0)
    (hmin : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ₀‖ ≤ ‖ζ‖)
    (hradius : ∀ ζ : ℂ, (derivative P).eval ζ = 0 → ‖ζ₀ / ζ - 1‖ ≤ 1 / (8 * (n : ℝ) ^ 4)) :
    1 / (n : ℝ) ≤ ‖P.eval ζ₀ / ζ₀‖ ∧
      ((1 / (n : ℝ) < ‖P.eval ζ₀ / ζ₀‖) ∨
        (∀ z : ℂ, P.eval z = (1 - (1 - ζ₀⁻¹ * z) ^ n) / ((n : ℂ) * ζ₀⁻¹))) := by
  have hζ₀_ne : ζ₀ ≠ 0 := by
    intro h0; rw [h0] at hcrit₀; exact one_ne_zero (hP'0.symm.trans hcrit₀)
  rcases exists_invCrits_representation (by omega : 2 ≤ n) P hdeg hP0 hP'0 with ⟨w, hw, hP⟩
  rw [hP] at hcrit₀
  rcases (is_crit_polyFromInvCrits_iff (by omega) w hw ζ₀).mp hcrit₀ with ⟨j₀, rfl⟩
  set σ : Equiv.Perm (Fin (n - 1)) := Equiv.swap j₀ ⟨n - 2, by omega⟩
  set w' : Fin (n - 1) → ℂ := fun k => w (σ k)
  have hP' : P = polyFromInvCrits n w' := by
    rw [hP]; exact (polyFromInvCrits_comp_equiv w σ).symm
  have hw'last : w' ⟨n - 2, by omega⟩ = w j₀ := by simp [w', σ]
  set u : Fin (n - 1) → ℂ := fun k => (w j₀)⁻¹ * w' k
  have hulast : u ⟨n - 2, by omega⟩ = 1 := by
    dsimp [u]; rw [hw'last, inv_mul_cancel₀ (hw j₀)]
  set u_rest : Fin (n - 2) → ℂ := fun i => u ⟨i.val, by omega⟩
  have hudisk : ∀ i : Fin (n - 2), ‖u_rest i‖ ≤ 1 := by
    intro i
    set k : Fin (n - 1) := σ ⟨i.val, by omega⟩
    have hcritk : (derivative P).eval (w k)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w k (hw k)
    have hle := hmin (w k)⁻¹ hcritk
    rw [norm_inv, norm_inv] at hle
    have hwk_pos : 0 < ‖w k‖ := norm_pos_iff.mpr (hw k)
    have hwj_pos : 0 < ‖w j₀‖ := norm_pos_iff.mpr (hw j₀)
    dsimp [u_rest, u, w', k]
    rw [norm_mul, norm_inv]
    have h1 : ‖w k‖ ≤ ‖w j₀‖ := by
      have := mul_le_mul_of_nonneg_right hle (mul_nonneg (le_of_lt hwj_pos) (le_of_lt hwk_pos))
      have hL : ‖w j₀‖⁻¹ * (‖w j₀‖ * ‖w k‖) = ‖w k‖ := by field_simp [ne_of_gt hwj_pos]
      have hR : ‖w k‖⁻¹ * (‖w j₀‖ * ‖w k‖) = ‖w j₀‖ := by field_simp [ne_of_gt hwk_pos]
      linarith
    calc ‖w j₀‖⁻¹ * ‖w k‖ ≤ ‖w j₀‖⁻¹ * ‖w j₀‖ := mul_le_mul_of_nonneg_left h1 (by positivity)
      _ = 1 := inv_mul_cancel₀ (ne_of_gt hwj_pos)
  have hurad : ∀ i : Fin (n - 2), ‖u_rest i - 1‖ ≤ 1 / (8 * (n : ℝ) ^ 4) := by
    intro i
    set k : Fin (n - 1) := σ ⟨i.val, by omega⟩
    have hcritk : (derivative P).eval (w k)⁻¹ = 0 := by
      rw [hP]; exact is_critical_point_inv (by omega) w k (hw k)
    have hr := hradius (w k)⁻¹ hcritk
    have heq : (w j₀)⁻¹ / (w k)⁻¹ = u_rest i := by
      dsimp [u_rest, u, w', k]; rw [div_inv_eq_mul]
    rwa [heq] at hr
  have hquot_eq : P.eval (w j₀)⁻¹ / (w j₀)⁻¹ = P1Form n u_rest := by
    calc P.eval (w j₀)⁻¹ / (w j₀)⁻¹
        = (polyFromInvCrits n w').eval (w' ⟨n - 2, by omega⟩)⁻¹ / (w' ⟨n - 2, by omega⟩)⁻¹ := by
            rw [hw'last]
            exact congrArg (fun Q : ℂ[X] => Q.eval (w j₀)⁻¹ / (w j₀)⁻¹) hP'
      _ = dualSmaleQuotient n w' ⟨n - 2, by omega⟩ :=
            eval_div_eq_dualSmaleQuotient w' ⟨n - 2, by omega⟩ (by rw [hw'last]; exact hw j₀)
      _ = dualSmaleQuotient n u ⟨n - 2, by omega⟩ :=
            (dualSmaleQuotient_scale w' ⟨n - 2, by omega⟩ (inv_ne_zero (hw j₀))).symm
      _ = P1Form n u_rest := dualSmaleQuotient_at_one n (by omega) u hulast
  rw [hquot_eq]
  have hlb_sq := dual_smale_strict_local_minimum hn u_rest hudisk hurad
  have hlb : 1 / (n : ℝ) ≤ ‖P1Form n u_rest‖ := by
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
    have h1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 1 by omega)
    have h2_pos : (0 : ℝ) < ((n - 2 : ℕ) : ℝ) := by exact_mod_cast (show 0 < n - 2 by omega)
    have hnn : 0 ≤ ((n : ℝ) / (2 * ((n - 1 : ℕ) : ℝ) ^ 2 * ((n - 2 : ℕ) : ℝ))) * (∑ k, (u_rest k).im ^ 2) +
        (1 / (2 * ((n - 1 : ℕ) : ℝ))) * (∑ k, ((u_rest k).re - 1) ^ 2) :=
      add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
        (mul_nonneg (by positivity) (Finset.sum_nonneg (fun _ _ => sq_nonneg _)))
    have hge1 : 1 ≤ ‖(n : ℂ) * P1Form n u_rest‖ := by nlinarith [norm_nonneg ((n : ℂ) * P1Form n u_rest)]
    rw [norm_mul, Complex.norm_natCast] at hge1
    rw [div_le_iff₀ hn_pos]; linarith
  refine ⟨hlb, ?_⟩
  by_cases hex : ∃ i : Fin (n - 2), u_rest i ≠ 1
  · left; exact dual_smale_strict_local_minimum_strict hn u_rest hudisk hurad hex
  · right
    push Not at hex
    have hw'_const : w' = fun _ : Fin (n - 1) => w j₀ := by
      ext k
      by_cases hk : k.val = n - 2
      · have hkeq : k = ⟨n - 2, by omega⟩ := Fin.ext hk
        rw [hkeq, hw'last]
      · have hklt : k.val < n - 2 := by omega
        have hu1 : (w j₀)⁻¹ * w' k = 1 := hex ⟨k.val, hklt⟩
        calc w' k = w j₀ * ((w j₀)⁻¹ * w' k) := by rw [← mul_assoc, mul_inv_cancel₀ (hw j₀), one_mul]
          _ = w j₀ * 1 := by rw [hu1]
          _ = w j₀ := mul_one _
    intro z
    rw [hP', hw'_const, inv_inv]
    exact polyFromInvCrits_const_eval (by omega) (w j₀) (hw j₀) z

end DualSmale
