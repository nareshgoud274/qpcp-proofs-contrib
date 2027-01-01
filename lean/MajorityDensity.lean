import Mathlib

/-!
# Permutation counts for majority measurements (QPCP discussion 489)

Companion lemmas for "How many moves does majority need?", added with the
public reproduction files. The general bound uses the shifted derivative
coefficients. The calibrated bound works with the normalized entry formula
on p. 2 over a ring admitting reduction mod 2^e.

The hypotheses connecting the physical effect to these formulas are explicit.
In particular this file does not formalize the gate circuit, change of basis
or realification. All arguments here concern exact representations.
-/

namespace MajorityDensity
open Finset Polynomial
noncomputable section

/-! ## 1. The quadratic in the derivative of the scalar majority tail -/

def quad (q : ℝ) : ℝ[X] :=
  C (q * (1-q)) + C (1-2*q)*X - X^2

def coeffs (q : ℝ) (m j : ℕ) : ℝ := (quad q ^ m).coeff j

theorem diff_identity (q : ℝ) (m : ℕ) :
    let F := quad q ^ m
    C (q*(1-q)) * derivative F + C (1-2*q) * (X * derivative F) -
      X * (X * derivative F) =
    C ((m:ℝ)*(1-2*q)) * F - C (2*(m:ℝ)) * (X * F) := by
  have he : quad q * derivative (quad q ^ m) =
      C (m:ℝ) * quad q ^ m * derivative (quad q) := by
    cases m with
    | zero => simp
    | succ k =>
      rw [derivative_pow, Nat.add_sub_cancel, pow_succ]
      ring
  have hd : derivative (quad q) = C (1-2*q) - 2*X := by
    simp [quad, pow_two, derivative_mul]
    ring
  rw [hd] at he
  dsimp only
  conv_lhs at he => lhs; unfold quad
  simp only [map_mul, map_ofNat] at he ⊢
  linear_combination he

theorem coeff_euler (F : ℝ[X]) (i : ℕ) :
    (X * derivative F).coeff i = (i:ℝ) * F.coeff i := by
  cases i with
  | zero => simp
  | succ j => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem recurrence (q : ℝ) (m j : ℕ) :
    ((j:ℝ)+2) * (q*(1-q)) * coeffs q m (j+2) =
      ((m:ℝ)-j-1)*(1-2*q)*coeffs q m (j+1) - (2*(m:ℝ)-j)*coeffs q m j := by
  have he := congrArg (fun f : ℝ[X] => f.coeff (j+1)) (diff_identity q m)
  simp only [coeff_sub, coeff_add, coeff_C_mul, coeff_X_mul, coeff_derivative,
    Nat.cast_succ] at he
  rw [coeff_euler] at he
  unfold coeffs
  linear_combination he

theorem no_adjacent_zeros {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    (m j : ℕ) (hj : j < 2*m) :
    coeffs q m j ≠ 0 ∨ coeffs q m (j+1) ≠ 0 := by
  induction j with
  | zero =>
    left
    rw [coeffs, coeff_zero_eq_eval_zero]
    simpa [quad] using pow_ne_zero m (mul_pos hq (sub_pos.mpr hq')).ne'
  | succ k ih =>
    by_contra! hz
    have h := recurrence q m k
    rw [hz.1,hz.2] at h
    have pos : 0 < 2*(m:ℝ)-k := by
      apply sub_pos.mpr
      exact_mod_cast (show k < 2*m by omega)
    have ck : coeffs q m k = 0 := by
      apply (mul_eq_zero.mp (show (2*(m:ℝ)-k)*coeffs q m k = 0 by linarith)).resolve_left pos.ne'
    exact (ih (by omega)).elim (fun e => e ck) (fun e => e hz.1)

/-! ## 2. A row support bound independent of signs or commutation -/

section Moves
variable {V I K : Type*} [Fintype V] [Fintype I] [DecidableEq V] [AddCommMonoid K]

/-- The diagonal is unconstrained. -/
def Listed (H : V → V → K) (x : V) (T : I → Equiv.Perm V) (w : I → K) :=
  ∀ y, y ≠ x → H x y = ∑ i, if T i x = y then w i else 0

omit [Fintype V] in
theorem row_bound {H : V → V → K} {x : V} {T : I → Equiv.Perm V} {w : I → K}
    (h : Listed H x T w) (s : Finset V)
    (hs : ∀ y ∈ s, y ≠ x ∧ H x y ≠ 0) : s.card ≤ Fintype.card I := by
  classical
  have inc : s ⊆ univ.image (fun i => T i x) := by
    intro y hy
    obtain ⟨hne,hn⟩ := hs y hy
    by_contra no
    apply hn
    rw [h y hne]
    exact sum_eq_zero fun i _ => ite_eq_right (fun e => no (mem_image.mpr ⟨i,mem_univ _,e⟩))
  exact (card_le_card inc).trans (card_image_le.trans (le_of_eq card_univ))

theorem dense_row {H : V → V → K} {x : V} {T : I → Equiv.Perm V} {w : I → K}
    (h : Listed H x T w) (hn : ∀ y, y ≠ x → H x y ≠ 0) :
    Fintype.card V - 1 ≤ Fintype.card I := by
  have e := row_bound h (univ.erase x) (fun y hy =>
    ⟨(mem_erase.mp hy).1, hn y (mem_erase.mp hy).1⟩)
  simpa using e

/-- With the coefficient-to-layer implication from the generating function on p. 1,
one of the two central layers must be present in the row at the empty set. -/
theorem central_layer {m : ℕ} (hm : 0 < m) {q : ℝ} (hq : 0 < q) (hq' : q < 1)
    {H : Finset (Fin (2*m+1)) → Finset (Fin (2*m+1)) → K}
    {T : I → Equiv.Perm (Finset (Fin (2*m+1)))} {w : I → K}
    (rep : Listed H ∅ T w)
    (transfer : ∀ j, coeffs q m j ≠ 0 → ∀ y, y.card = j+1 → H ∅ y ≠ 0) :
    Nat.choose (2*m+1) m ≤ Fintype.card I := by
  have layer (j : ℕ) (hj : coeffs q m j ≠ 0) :
      Nat.choose (2*m+1) (j+1) ≤ Fintype.card I := by
    have b := row_bound rep (univ.powersetCard (j+1)) (by
      intro y hy
      have e := (mem_powersetCard.mp hy).2
      exact ⟨card_pos.mp (by omega) |>.ne_empty, transfer j hj y e⟩)
    simpa using b
  rcases no_adjacent_zeros hq hq' m (m-1) (by omega) with ha|hb
  · simpa [Nat.sub_add_cancel hm] using layer _ ha
  · have h := layer _ hb
    rw [Nat.sub_add_cancel hm, show m+1 = 2*m+1-m by omega, Nat.choose_symm (by omega)] at h
    exact h

end Moves

/-! ## 3. The reduced entry sum on p. 2 -/

theorem small_binomial {n k e : ℕ} (he : 0 < e) (hk : k ≤ n) (hn : n < 2^e) :
    ((n.choose k : ℕ) : ZMod (2^e)) ≠ 0 := by
  rw [Ne, ZMod.natCast_eq_zero_iff]
  intro h
  have hle := (Nat.prime_two.pow_dvd_iff_le_factorization (Nat.choose_pos hk).ne').mp h
  have hne : n ≠ 0 := by
    intro hz
    subst n
    have h0 : k = 0 := by omega
    subst k
    simp at hle
    omega
  exact (Nat.not_le_of_gt (Nat.log_lt_of_lt_pow hne hn))
    (hle.trans Nat.factorization_choose_le_log)

variable {R : Type*} [CommRing R]

def normalized (h d r : ℕ) (p : R) (u : Fin r → R) (s : Finset (Fin r)) : R :=
  ∑ l ∈ Icc (max h d) r, (-1:R)^(l-h) * ((l-1).choose (h-1) : R) *
     (p^2)^(l-max h d) * ∑ t ∈ s.powersetCard (l-d), ∏ j ∈ t, (1-p*u j)

theorem reduction {e h d r : ℕ} (hh : h ≤ r) (hd : d ≤ r)
    (f : R →+* ZMod (2^e)) {p : R} (hp : f p = 0) (u : Fin r → R)
    (s : Finset (Fin r)) (hs : s.card = r-d) :
    f (normalized h d r p u s) =
      (-1)^(max h d-h) * ((max h d-1).choose (h-1) : ZMod (2^e)) *
      ((r-d).choose (max h d-d) : ZMod (2^e)) := by
  unfold normalized
  rw [map_sum, sum_eq_single_of_mem (max h d) (mem_Icc.mpr ⟨le_rfl,max_le hh hd⟩)]
  · simp [hp, hs]
  · intro l hl ne
    have hpos : l-max h d ≠ 0 := by have := (mem_Icc.mp hl).1; omega
    simp [hp, zero_pow hpos]

theorem normalized_ne {e h d r : ℕ} (he : 0 < e) (hh : h ≤ r) (hd : d ≤ r) (hr : r < 2^e)
    (f : R →+* ZMod (2^e)) {p : R} (hp : f p = 0) (u : Fin r → R)
    (s : Finset (Fin r)) (hs : s.card = r-d) :
    normalized h d r p u s ≠ 0 := by
  intro zero
  have h0 := reduction hh hd f hp u s hs
  rw [zero,map_zero] at h0
  rcases le_total d h with hdh|hhd
  · rw [max_eq_left hdh] at h0
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, one_mul] at h0
    exact small_binomial he (show h-d ≤ r-d by omega) (by omega : r-d < 2^e) h0.symm
  · rw [max_eq_right hhd] at h0
    simp only [Nat.sub_self, Nat.choose_zero_right,Nat.cast_one,mul_one] at h0
    have hn := small_binomial he (show h-1 ≤ d-1 by omega) (by omega : d-1 < 2^e)
    exact hn ((isUnit_neg_one.pow (d-h)).mul_right_eq_zero.mp h0.symm)


/-- The row formula after removing all factors known to be nonzero.
The local diagonal terms d_i and the prefactor can vary with the column.
For the concrete circuit the equal coordinates supply S, the map g embeds
the real coefficients into the scalar field, and f reduces odd-denominator
rationals modulo 2^e. -/
def HasEntryFormula {K : Type*} [Field K] {r h : ℕ}
    (p : R) (g : R →+* K)
    (H : Finset (Fin r) → Finset (Fin r) → K) (x : Finset (Fin r)) : Prop :=
  ∀ y, y ≠ x → ∃ (d : ℕ) (S : Finset (Fin r)) (u : Fin r → R) (a : K),
    d ≤ r ∧ S.card = r-d ∧ a ≠ 0 ∧ H x y = a * g (normalized h d r p u S)

/-- A diagonal plus any list of permutation matrices must meet the row count.
No commutativity or weight sign restriction is assumed. -/
theorem exact_count {K I : Type*} [Field K] [Fintype I] {r h e : ℕ}
    (he : 0 < e) (hr : r < 2^e) (hh : h ≤ r)
    (f : R →+* ZMod (2^e)) {p : R} (hp : f p = 0)
    (g : R →+* K) (hg : Function.Injective g)
    {H : Finset (Fin r) → Finset (Fin r) → K} {x : Finset (Fin r)}
    (entries : HasEntryFormula (h := h) p g H x)
    {T : I → Equiv.Perm (Finset (Fin r))} {w : I → K}
    (rep : Listed H x T w) : 2^r - 1 ≤ Fintype.card I := by
  have all : ∀ y, y ≠ x → H x y ≠ 0 := by
    intro y hy
    obtain ⟨d, S, u, a, hd, hs, ha, hyx⟩ := entries y hy
    rw [hyx]
    apply mul_ne_zero ha
    intro hz
    exact normalized_ne he hh hd hr f hp u S hs (hg (hz.trans (map_zero g).symm))
  have b := dense_row rep all
  rw [Fintype.card_finset, Fintype.card_fin] at b
  exact b

/-- For 9,075 copies, reducing modulo 2^14 already suffices. -/
theorem calibrated_count {K I : Type*} [Field K] [Fintype I]
    (f : R →+* ZMod (2^14)) {p : R} (hp : f p = 0)
    (g : R →+* K) (hg : Function.Injective g)
    {H : Finset (Fin 9075) → Finset (Fin 9075) → K} {x : Finset (Fin 9075)}
    (entries : HasEntryFormula (h := 4538) p g H x)
    {T : I → Equiv.Perm (Finset (Fin 9075))} {w : I → K}
    (rep : Listed H x T w) : 2^9075 - 1 ≤ Fintype.card I :=
  exact_count (e := 14) (h := 4538) (r := 9075) (by decide) (by decide) (by decide)
    f hp g hg entries rep

#print axioms exact_count
#print axioms calibrated_count


#print axioms recurrence
#print axioms no_adjacent_zeros
#print axioms row_bound
#print axioms dense_row
#print axioms central_layer
#print axioms small_binomial
#print axioms reduction
#print axioms normalized_ne
end
end MajorityDensity
