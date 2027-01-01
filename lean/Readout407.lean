import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/- Original module: Kernel -/
section
/- The real inner product on a complex Hilbert space also suffices here.
T can be the positive square root of the tested contraction. -/
namespace NoisyReadout
open scoped RealInnerProductSpace
noncomputable section

theorem clear_bound {p D q : ℝ} (hp : 0 < p) (hd : 0 ≤ D)
    (h : (D + p)^2 * (p*q) ≤ D^2 * p + p^2 * D) :
    q ≤ D/(p+D) := by
  have hpos : 0 < p+D := by linarith
  apply (le_div_iff₀ hpos).mpr
  apply le_of_mul_le_mul_left _ (show 0 < p * (p+D) by positivity)
  calc
    p * (p+D) * (q * (p+D)) = (D+p)^2 * (p*q) := by ring
    _ ≤ _ := h
    _ = p * (p+D) * D := by ring

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]

theorem norm_scale (t : ℝ) (x : E) : ‖t • x‖^2 = t^2 * ‖x‖^2 := by
  rw [norm_smul, mul_pow, Real.norm_eq_abs, sq_abs]

theorem kernel_bound (T : E →ₗ[ℝ] F) (hc : ∀ z, ‖T z‖ ≤ ‖z‖)
    (x y : E) (hz : T (x+y) = 0) (ho : ⟪x,y⟫ = 0)
    (p D q : ℝ) (hp : 0 < p) (hx : ‖x‖^2 = p) (hy : ‖y‖^2 ≤ D)
    (he : ‖T x‖^2 = p*q) : q ≤ D/(p+D) := by
  have hn : 0 ≤ D := (sq_nonneg _).trans hy
  have hy' : T y = -T x := by
    rw [map_add, add_comm] at hz
    exact eq_neg_of_add_eq_zero_left hz
  have hlin : T (D • x - p • y) = (D+p) • T x := by
    rw [map_sub, map_smul, map_smul, hy', smul_neg, sub_neg_eq_add, add_smul]
  have htest := pow_le_pow_left₀ (norm_nonneg _) (hc (D • x - p • y)) 2
  rw [hlin, norm_scale, he, norm_sub_sq_real, real_inner_smul_left,
      real_inner_smul_right, ho, norm_scale, norm_scale, hx] at htest
  apply clear_bound hp hn
  linarith [mul_le_mul_of_nonneg_left hy (sq_nonneg p)]

theorem conditional_power (r : ℕ) (η γ δ : ℝ)
    (hη : 0 < η) (hγ : 0 < γ) (hu : η ≤ 1/2) (hd : 0 ≤ δ) :
    (1-η)^r * δ / ((η*γ)^r + (1-η)^r * δ) =
    (((1-η)/(η*γ))^r * δ) / (1 + ((1-η)/(η*γ))^r * δ) := by
  have h : 0 < 1-η := by linarith
  rw [div_pow]
  field_simp

theorem fraction_le (p D : ℝ) (hp : 0 < p) (hd : 0 ≤ D) :
    D/(p+D) ≤ D/p := by
  exact div_le_div_of_nonneg_left hd hp (by linarith)

theorem monotone_fault (p D d : ℝ) (hp : 0 < p) (hd : 0 ≤ d) (h : d ≤ D) :
    d/(p+d) ≤ D/(p+D) := by
  have hD : 0 ≤ D := hd.trans h
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

#print axioms clear_bound
#print axioms norm_scale
#print axioms kernel_bound
#print axioms conditional_power
#print axioms fraction_le
#print axioms monotone_fault
end
end NoisyReadout
end

/- Original module: Average -/
section
/- The argument chooses y after averaging the parent checks.  A diagonal
compression on *all* noise labels then gives a uniform Rayleigh estimate. -/
namespace NoisyReadout
open Finset
noncomputable section
variable {Y S N : Type*} [Fintype Y] [Fintype S] [Fintype N]

theorem one_choice (p f : Y → ℝ) (cap : ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (hc : ∑ y, p y * f y ≤ cap) : ∃ y, f y ≤ cap := by
  by_contra! h
  have hx : ∃ y, 0 < p y := by
    by_contra! h'
    have hz : ∑ y, p y ≤ 0 := sum_nonpos (fun i _ => h' i)
    linarith
  obtain ⟨j,hj⟩ := hx
  have hlt : ∑ y, p y * cap < ∑ y, p y * f y := by
    refine sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left (h i).le (hp i)) ?_
    exact ⟨j,mem_univ j,mul_lt_mul_of_pos_left (h j) hj⟩
  rw [← sum_mul, hs, one_mul] at hlt
  exact not_le.mpr hlt hc

theorem average_checks (p : Y → ℝ) (w b : S → ℝ) (c : S → Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1)
    (hw : ∀ i, 0 ≤ w i) (hc : ∀ i, ∑ y, p y * c i y ≤ b i) :
    ∃ y, ∑ i, w i * c i y ≤ ∑ i, w i * b i := by
  apply one_choice p (fun y => ∑ i, w i * c i y) _ hp hs
  calc
    ∑ y, p y * ∑ i, w i * c i y = ∑ y, ∑ i, w i * (p y * c i y) := by
      apply sum_congr rfl
      intro y _
      rw [mul_sum]
      exact sum_congr rfl (fun i _ => mul_left_comm ..)
    _ = ∑ i, w i * ∑ y, p y * c i y := by
      rw [sum_comm]
      exact sum_congr rfl fun i _ => (mul_sum ..).symm
    _ ≤ ∑ i, w i * b i := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (hw i)

theorem diagonal_value [DecidableEq N] (A : N → N → ℝ) (e : ℝ)
    (ha : ∀ i j, A i j = if i = j then e else 0)
    (v : N → ℝ) :
    ∑ i, ∑ j, v i * A i j * v j = e * ∑ i, (v i)^2 := by
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [ha, ite_eq_left rfl]
    ring
  · intro j _ hji
    rw [ha, ite_eq_right (Ne.symm hji), mul_zero, zero_mul]
  · simp

theorem whole_space [DecidableEq N] (p : Y → ℝ) (w b : S → ℝ)
    (c : S → Y → ℝ) (A : S → Y → N → N → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) (hw : ∀ i, 0 ≤ w i)
    (hc : ∀ i, ∑ y, p y * c i y ≤ b i)
    (ha : ∀ s y i j, A s y i j = if i = j then c s y else 0) :
    ∃ y, ∀ v : N → ℝ, ∑ i, (v i)^2 = 1 →
      ∑ s, w s * (∑ i, ∑ j, v i * A s y i j * v j) ≤ ∑ s, w s * b s := by
  obtain ⟨y,hy⟩ := average_checks p w b c hp hs hw hc
  refine ⟨y,fun v hv => ?_⟩
  simp_rw [diagonal_value (A _ y) _ (ha _ y) v, hv, mul_one]
  exact hy

#print axioms one_choice
#print axioms average_checks
#print axioms diagonal_value
#print axioms whole_space
end
end NoisyReadout
end

/- Original module: Superposition -/
section
/- No reality restriction on the trial amplitudes or the tested operators. -/
namespace NoisyReadout
open Finset
open scoped ComplexInnerProductSpace
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable {N Y S : Type*} [Fintype N] [Fintype Y] [Fintype S]

omit [Fintype N] in
theorem complex_sum (u : N → E) (a : N → ℂ)
    (ho : ∀ i j, i ≠ j → ⟪u i,u j⟫ = 0) (s : Finset N) :
    ‖∑ i ∈ s, a i • u i‖^2 = ∑ i ∈ s, ‖a i‖^2 * ‖u i‖^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    rw [sum_insert hi, sum_insert hi]
    have h : ⟪a i • u i, ∑ j ∈ s, a j • u j⟫ = 0 := by
      rw [inner_sum]
      refine sum_eq_zero fun j hj => ?_
      have ne : i ≠ j := by
        intro he
        exact hi (he ▸ hj)
      rw [inner_smul_left, inner_smul_right, ho i j ne, mul_zero, mul_zero]
    have hadd := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _ h
    simp only [← pow_two] at hadd
    rw [hadd, ih, norm_smul, mul_pow]

theorem same_cost (T : E →ₗ[ℂ] F) (u : N → E) (e : ℝ)
    (ho : ∀ i j, i ≠ j → ⟪T (u i),T (u j)⟫ = 0)
    (hd : ∀ i, ‖T (u i)‖^2 = e) (a : N → ℂ) (ha : ∑ i, ‖a i‖^2 = 1) :
    ‖T (∑ i, a i • u i)‖^2 = e := by
  simp only [map_sum, map_smul]
  rw [complex_sum (fun i => T (u i)) a ho]
  simp_rw [hd]
  rw [← sum_mul, ha, one_mul]

theorem choice_complex (T : S → E →ₗ[ℂ] F) (u : Y → N → E)
    (w b : S → ℝ) (p : Y → ℝ) (c : S → Y → ℝ)
    (hu : ∀ y i, ‖u y i‖^2 = 1)
    (hv : ∀ y i j, i ≠ j → ⟪u y i,u y j⟫ = 0)
    (ho : ∀ s y i j, i ≠ j → ⟪T s (u y i),T s (u y j)⟫ = 0)
    (hd : ∀ s y i, ‖T s (u y i)‖^2 = c s y)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) (hw : ∀ s, 0 ≤ w s)
    (hc : ∀ s, ∑ y, p y * c s y ≤ b s) :
    ∃ y, ∀ a : N → ℂ, ∑ i, ‖a i‖^2 = 1 →
      ‖∑ i, a i • u y i‖^2 = 1 ∧
      ∑ s, w s * ‖T s (∑ i, a i • u y i)‖^2 ≤ ∑ s, w s * b s := by
  obtain ⟨y,hy⟩ := average_checks p w b c hp hs hw hc
  refine ⟨y,fun a ha => ⟨?_,?_⟩⟩
  · rw [complex_sum (u y) a (hv y)]
    simp_rw [hu, mul_one]
    exact ha
  · have step : ∀ s, ‖T s (∑ i, a i • u y i)‖^2 = c s y :=
      fun s => same_cost (T s) (u y) (c s y) (ho s y) (hd s y) a ha
    simp_rw [step]
    exact hy

#print axioms complex_sum
#print axioms same_cost
#print axioms choice_complex
end
end NoisyReadout
end

/- Original module: Mask -/
section
/- Abstract version of the two ingredients of the polynomial trial.
The visible coordinates permute the mask set, while complementary
coordinates recover both labels. -/
namespace NoisyReadout
open Finset
open scoped ComplexInnerProductSpace
noncomputable section
variable {N A L X E : Type*} [Fintype A] [Fintype L]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E]

theorem mask_off (v : N → A → E) (outside : N × A → X)
    (hinj : Function.Injective outside)
    (orth : ∀ i a j b, outside (i,a) ≠ outside (j,b) → ⟪v i a, v j b⟫ = 0)
    (t : ℂ) (i j : N) (hne : i ≠ j) :
    ⟪∑ a, t • v i a, ∑ b, t • v j b⟫ = 0 := by
  rw [sum_inner]
  refine sum_eq_zero fun a _ => ?_
  rw [inner_sum]
  refine sum_eq_zero fun b _ => ?_
  have hd : outside (i,a) ≠ outside (j,b) := by
    intro h
    exact hne (congrArg Prod.fst (hinj h))
  rw [inner_smul_left, inner_smul_right, orth i a j b hd, mul_zero, mul_zero]

theorem mask_diag (v : N → A → E) (outside : N × A → X)
    (hinj : Function.Injective outside)
    (orth : ∀ i a j b, outside (i,a) ≠ outside (j,b) → ⟪v i a, v j b⟫ = 0)
    (visible : N → A ≃ L) (cost : L → ℝ)
    (hc : ∀ i a, ‖v i a‖^2 = cost (visible i a)) (t : ℂ) (i : N) :
    ‖∑ a, t • v i a‖^2 = ‖t‖^2 * ∑ l, cost l := by
  have ha : ∀ a b, a ≠ b → ⟪v i a,v i b⟫ = 0 := by
    refine fun a b h => orth i a i b ?_
    intro he
    exact h (congrArg Prod.snd (hinj he))
  rw [complex_sum (v i) (fun _ => t) ha]
  simp_rw [hc]
  rw [← mul_sum, Equiv.sum_comp (visible i) cost]

theorem mask_unit (v : N → A → E) (outside : N × A → X)
    (hinj : Function.Injective outside)
    (orth : ∀ i a j b, outside (i,a) ≠ outside (j,b) → ⟪v i a, v j b⟫ = 0)
    (hu : ∀ i a, ‖v i a‖^2 = 1) (t : ℂ) (ht : ‖t‖^2 * Fintype.card A = 1)
    (i : N) : ‖∑ a, t • v i a‖^2 = 1 := by
  rw [mask_diag v outside hinj orth (fun _ => Equiv.refl A) (fun _ => 1) hu t i]
  simpa using ht

#print axioms mask_off
#print axioms mask_diag
#print axioms mask_unit
end
end NoisyReadout
end

/- Original module: Readout -/
section
namespace NoisyReadout
open Finset
open scoped ComplexInnerProductSpace
noncomputable section
variable {Y X S : Type*} [Fintype Y] [Fintype X] [Fintype S]

theorem noise_floor (r : ℕ) (γ : ℝ) (hg : 0 < γ) (hu : γ ≤ 1/2)
    (matchBit : Fin r → Bool) :
    γ^r ≤ ∏ i, if matchBit i then 1-γ else γ := by
  have h : ∏ _i : Fin r, γ = γ^r := by simp
  rw [← h]
  refine prod_le_prod₀ (fun i _ => hg.le) (fun i _ => ?_)
  split <;> linarith

theorem marginal_domination (p c q : Y → ℝ) (a : ℝ)
    (hp : ∀ y, 0 ≤ p y) (hc : ∀ y, 0 ≤ c y) (hq : ∀ y, a ≤ q y) :
    a * ∑ y, p y * c y ≤ ∑ y, p y * q y * c y := by
  rw [mul_sum]
  refine sum_le_sum fun y _ => ?_
  rw [← mul_assoc, mul_comm a]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hq y) (hp y)) (hc y)

theorem thin_prob (p q : ℝ) (hp : 0 < p) (hq : p ≤ q) :
    0 ≤ p/q ∧ p/q ≤ 1 ∧ q * (p/q) = p := by
  have h : 0 < q := hp.trans_le hq
  exact ⟨by positivity, (div_le_one h).mpr hq, mul_div_cancel₀ _ h.ne'⟩

omit [Fintype Y] [Fintype X] in
theorem infer_outcome {O : Type*} (label : Y → X → O)
    (h : ∀ x, Function.Injective (fun y => label y x)) :
    Function.Injective (fun z : Y × X => (z.2, label z.1 z.2)) := by
  rintro ⟨y,x⟩ ⟨y',x'⟩ he
  simp only [Prod.mk.injEq] at he
  rcases he with ⟨rfl, hm⟩
  exact Prod.ext (h x hm) rfl

theorem thin_mean (p q c : Y → ℝ) (a : ℝ)
    (ha : 0 < a) (hq : ∀ i, a ≤ q i) :
    ∑ y, p y * q y * (a/q y) * c y = a * ∑ y, p y * c y := by
  rw [mul_sum]
  refine sum_congr rfl fun y _ => ?_
  rw [mul_assoc (p y) (q y), (thin_prob a (q y) ha (hq y)).2.2]
  ring

theorem thin_mass (p q : Y → ℝ) (a : ℝ) (hs : ∑ y, p y = 1)
    (ha : 0 < a) (hq : ∀ i, a ≤ q i) :
    ∑ y, p y * q y * (a/q y) = a := by
  simpa [hs] using thin_mean p q (fun _ => 1) a ha hq

theorem conditional_caps (r : S → ℕ) (η γ : ℝ)
    (D : S → ℝ) (hη : 0 < η) (hγ : 0 < γ) (hu : η ≤ 1/2) (hd : ∀ s, 0 ≤ D s)
    (p : Y → ℝ) (w : S → ℝ) (c : S → Y → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hs : ∑ y, p y = 1) (hw : ∀ s, 0 ≤ w s)
    (bound : ∀ s, ∑ y, p y * c s y ≤
        (1-η)^(r s) * D s / ((η*γ)^(r s) + (1-η)^(r s) * D s)) :
    ∃ y, ∑ s, w s * c s y ≤
        ∑ s, w s * ((((1-η)/(η*γ))^(r s) * D s) /
             (1+((1-η)/(η*γ))^(r s) * D s)) := by
  apply average_checks p w (fun s => (((1-η)/(η*γ))^(r s) * D s) /
             (1+((1-η)/(η*γ))^(r s) * D s)) c hp hs hw
  intro s
  exact (bound s).trans_eq (conditional_power _ _ _ _ hη hγ hu (hd s))

theorem exterior_tail {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (v : X → E) (a : X → ℂ) (cost : ℝ)
    (ho : ∀ i j, i ≠ j → ⟪v i,v j⟫ = 0)
    (hc : ∀ i, ‖v i‖^2 ≤ cost) (D : ℝ) (hp : 0 ≤ cost)
    (hd : ∑ i, ‖a i‖^2 ≤ D) :
    ‖∑ i, a i • v i‖^2 ≤ cost*D := by
  rw [complex_sum v a ho]
  calc
    _ ≤ ∑ i, ‖a i‖^2*cost :=
      sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hc i) (sq_nonneg _)
    _ ≤ _ := by rw [← sum_mul, mul_comm]; exact mul_le_mul_of_nonneg_left hd hp

#print axioms noise_floor
#print axioms marginal_domination
#print axioms thin_prob
#print axioms infer_outcome
#print axioms thin_mean
#print axioms thin_mass
#print axioms conditional_caps
#print axioms exterior_tail
end
end NoisyReadout
end

/- Original module: Star -/
section
namespace NoisyReadout
noncomputable section

/- Scalar reductions for the star. Parameters n and l below denote the
source dimension and the zero-output singular value squared. -/
theorem edge_rejection (s l : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < l) :
    1 - l/(s/2+(1-s)*l) = s*(1-2*l)/(s+2*(1-s)*l) := by
  have h0 : 0 ≤ (1-s)*l := mul_nonneg (by linarith) hl.le
  have h1 : 0 < s/2+(1-s)*l := by linarith
  have h2 : 0 < s+2*(1-s)*l := by linarith
  field_simp
  ring

theorem zero_overlap (s l eta : ℝ) (hs : 0 < s) (hs' : s ≤ 1) (hl : 0 < l) :
    1 - (s*eta/2+(1-s)*l)/(s/2+(1-s)*l) =
      s*(1-eta)/(s+2*(1-s)*l) := by
  have h0 : 0 ≤ (1-s)*l := mul_nonneg (by linarith) hl.le
  have h1 : 0 < s/2+(1-s)*l := by linarith
  have h2 : 0 < s+2*(1-s)*l := by linarith
  field_simp
  ring

theorem zero_largest (s l eta z : ℝ) (hs : 0 < s) (hs' : s ≤ 1)
    (hl : 0 < l) (he' : eta ≤ 1) (hz : 0 ≤ z) (hz' : z ≤ l) :
    (s*eta/2+(1-s)*z)/(s/2+(1-s)*z) ≤
    (s*eta/2+(1-s)*l)/(s/2+(1-s)*l) := by
  have h0 : 0 ≤ 1-s := by linarith
  have h1 : 0 ≤ 1-eta := by linarith
  have h2 : 0 ≤ l-z := by linarith
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have hp : 0 ≤ s*(1-s)*(1-eta)*(l-z) := by positivity
  linarith

/- Weighted Gram upper bound under a two-projection overlap estimate.
The variables x,y are the lengths of the two input components. -/
theorem gram_cap (w u L t x y : ℝ) (hL : L < u)
    (ht : t^2 ≤ (u-L)*(w-L)) :
    w*x^2+2*t*x*y+u*y^2 ≤ (w+u-L)*(x^2+y^2) := by
  have he : 0 ≤ ((u-L)*(w-L)-t^2)*y^2 :=
    mul_nonneg (sub_nonneg.mpr ht) (sq_nonneg _)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr hL)
  linarith [sq_nonneg ((u-L)*x - t*y)]

theorem pair_floor (w u ell t : ℝ) (hw : 0 < w) (hu : 0 < u)
    (_he : ell ≤ 1) (ht : t^2 ≤ w*u*(1-ell)) :
    let L := w*u*ell/(w+u)
    L < u ∧ t^2 ≤ (u-L)*(w-L) := by
  let L := w*u*ell/(w+u)
  have hsum : L*(w+u) = w*u*ell := div_mul_cancel₀ _ (by positivity)
  refine ⟨?_,?_⟩
  · rw [div_lt_iff₀ (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left _he (show 0 ≤ w*u by positivity)]
  · change t^2 ≤ (u-L)*(w-L)
    linarith [sq_nonneg L]

theorem center_gain (c e : ℝ) (hc : 0 ≤ c) (h : c < 1) (he : e ≤ 1) :
    (e-c)/(2*(1-c)) ≤ (e+c)/2 := by
  rw [div_le_div_iff₀ (mul_pos (by norm_num) (sub_pos.mpr h)) (by norm_num)]
  nlinarith [mul_nonneg hc (show 0 ≤ 2-e-c by linarith)]

theorem star_interval :
    let s : ℝ := 1 / (45^2 * ((2^56)^2 - 1))
    let l : ℝ := 1 / (20 * 2^71)
    let c : ℝ := s*(2^56-1)/(1+s*(2^56-1))
    let e : ℝ := s*(1-2*l)/(s+2*(1-s)*l)
    let ell : ℝ := s*(1-1/4)/(s+2*(1-s)*l)
    (53589/10^20 < ((1/2)*(7/8)*ell)/((1/2)+(7/8))) ∧
    ((e-c)/(2*(1-c)) < 112283/10^20) := by
  norm_num

#print axioms edge_rejection
#print axioms zero_overlap
#print axioms zero_largest
#print axioms gram_cap
#print axioms pair_floor
#print axioms center_gain
#print axioms star_interval
end
end NoisyReadout
end
