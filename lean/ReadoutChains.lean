import Mathlib.Analysis.Convex.SpecificFunctions.Pow
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.Linarith
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Analysis.InnerProductSpace.Orthonormal
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.Algebra.Equiv
import Mathlib.Data.Finset.Powerset
import Mathlib.Data.Finset.Dedup
import Mathlib.Algebra.Module.Submodule.LinearMap
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.NormNum

/- Original module: Retention -/
section
/- A finite Pauli retention calculation. The array w is the list of squared
Pauli coefficients, summed over the other vertices on one side of the
graph, for a fixed first vertex. Its total mass N is n-1. -/
namespace Reused
open Finset

private theorem sum_div {ι : Type*} {s : Finset ι} {f : ι → ℝ} {z : ℝ} :
    (∑ i ∈ s, f i)/z = ∑ i ∈ s, f i/z := by
  simp only [div_eq_mul_inv,Finset.sum_mul]

theorem weighted_retention {ι : Type*} (I : Finset ι)
    (w : ι → ℝ) (k : ι → ℕ) (N a : ℝ)
    (hw : ∀ i ∈ I, 0 ≤ w i) (hN : 0 < N) (hwt : ∑ i ∈ I, w i = N)
    (hp : ∑ i ∈ I, w i * (1/3:ℝ)^(k i) ≤ 1)
    (ha : 0 ≤ a) (ha' : a ≤ 1) :
    ∑ i ∈ I, w i * ((1/3:ℝ)^a)^(k i) ≤ N * (1/N)^a := by
  let x := fun i => (1/3:ℝ)^(k i)
  let p := fun i => w i / N
  have h0 : ∀ i ∈ I, 0 ≤ p i := fun i hi => div_nonneg (hw i hi) hN.le
  have h1 : ∑ i ∈ I, p i = 1 := by
    dsimp only [p]
    rw [← sum_div,hwt,div_self hN.ne']
  have h2 : ∀ i ∈ I, x i ∈ Set.Ici (0:ℝ) := by
    intro i _
    change 0 ≤ (1/3:ℝ)^(k i)
    positivity
  have hj := (Real.concaveOn_rpow ha ha').le_map_sum h0 h1 h2
  simp only [smul_eq_mul] at hj
  have hu : (∑ i ∈ I, p i * x i) ≤ 1/N := by
    dsimp only [p,x]
    simp_rw [div_mul_eq_mul_div]
    rw [← sum_div]
    exact div_le_div_of_nonneg_right hp hN.le
  have hn : 0 ≤ ∑ i ∈ I, p i * x i :=
    sum_nonneg (fun i hi => mul_nonneg (h0 i hi) (h2 i hi))
  have ht := hj.trans (Real.rpow_le_rpow hn hu ha)
  have hpow : ∀ i, (x i)^a = ((1/3:ℝ)^a)^(k i) := by
    intro i
    dsimp only [x]
    rw [← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3), mul_comm,
        Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 1/3)]
  simp_rw [hpow] at ht
  dsimp only [p] at ht
  simp_rw [div_mul_eq_mul_div] at ht
  rw [← sum_div, div_le_iff₀ hN, mul_comm _ N] at ht
  exact ht

theorem third_retention (N : ℝ) (L : ℕ)
    (hL : 1 ≤ L) (hN : (3:ℝ)^L ≤ N) :
    (1/N) ^ (1/(L:ℝ)) ≤ (1/3 : ℝ) := by
  have h₁ : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  calc
    _ ≤ (1/(3:ℝ)^L) ^ (1/(L:ℝ)) := by
      apply Real.rpow_le_rpow
      · exact div_nonneg zero_le_one (le_trans (by positivity) hN)
      · exact one_div_le_one_div_of_le (by positivity) hN
      · positivity
    _ = (1/3:ℝ) := by
      rw [← one_div_pow, ← Real.rpow_natCast_mul (by norm_num : (0:ℝ) ≤ 1/3)]
      rw [mul_one_div,div_self h₁.ne',Real.rpow_one]

theorem noise_price (L : ℕ) (hL : 1 ≤ L) :
    (1 - (1/3:ℝ)^(1/(L:ℝ))) * L ≤ 2 := by
  have h₁ : (0:ℝ) < L := by exact_mod_cast (show 0 < L by omega)
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/3)]
  have he := Real.add_one_le_exp (Real.log (1/3) * (1/(L:ℝ)))
  have hh := mul_le_mul_of_nonneg_right he h₁.le
  have hlog := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 3)
  rw [one_div (3:ℝ),Real.log_inv] at hh ⊢
  have hcancel : (-Real.log 3 * (1/(L:ℝ))) * L = -Real.log 3 := by field_simp
  rw [add_mul, hcancel] at hh
  linarith

#print axioms weighted_retention
#print axioms third_retention
#print axioms noise_price
end Reused
end

/- Original module: Expansion -/
section
/- The spectral step of the obstruction. W is a normalized biadjacency
matrix. Row and column balance and contraction off constants are hypotheses.
All vector coordinates are real, so complex matrices can be realified. -/
namespace Reused
open Finset
variable {I K : Type*} [Fintype I] [Fintype K]
variable (W : I → I → ℝ) (lam : ℝ)

def applyW (y : I → ℝ) (i : I) : ℝ := ∑ j, W i j * y j

def Contraction : Prop :=
  ∀ y : I → ℝ, (∑ i, y i) = 0 →
    ∑ i, (applyW W y i)^2 ≤ lam^2 * ∑ i, (y i)^2

def Regular : Prop :=
  (∀ i, ∑ j, W i j = 1) ∧ (∀ j, ∑ i, W i j = 1)

theorem centered_bound (hc : Contraction W lam) (hl : 0 < lam)
    (x y : I → ℝ) (hy : ∑ i, y i = 0) :
    2 * ∑ i, x i * applyW W y i ≤ lam * ((∑ i, (x i)^2) + ∑ i, (y i)^2) := by
  have hsq : 0 ≤ ∑ i, (lam*x i - applyW W y i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  have heq : ∑ i, (lam*x i - applyW W y i)^2 =
      lam^2 * (∑ i, (x i)^2) - 2 * lam * (∑ i, x i * applyW W y i) +
        ∑ i, (applyW W y i)^2 := by
    rw [mul_sum,mul_sum,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  rw [heq] at hsq
  apply le_of_mul_le_mul_left _ hl
  linarith [hc y hy]

private theorem centered_sq (x : I → ℝ) (a : ℝ) :
    ∑ i, (x i - a)^2 = (∑ i, x i^2) - 2*a*∑ i, x i + Fintype.card I * a^2 := by
  have hh : ∑ _i : I, a^2 = Fintype.card I * a^2 := by simp
  rw [mul_sum,← hh,← sum_sub_distrib,← sum_add_distrib]
  exact sum_congr rfl fun i _ => by ring

theorem spectral_scalar [Nonempty I] (hr : Regular W) (hc : Contraction W lam)
    (hl : 0 < lam) (x y : I → ℝ) :
    2 * ∑ i, x i * applyW W y i ≤
        lam * ((∑ i, (x i)^2) + ∑ i, (y i)^2) +
        (1-lam) / Fintype.card I * ((∑ i, x i)^2 + (∑ i, y i)^2) := by
  let n := (Fintype.card I : ℝ)
  have hn : 0 < n := by dsimp [n]; positivity
  let a := (∑ i, x i) / n
  let b := (∑ i, y i) / n
  have ha : n*a = ∑ i, x i := by dsimp only [a]; field_simp
  have hb : n*b = ∑ i, y i := by dsimp only [b]; field_simp
  have hz : (∑ i, (y i - b)) = 0 := by
    rw [sum_sub_distrib,← hb]
    simp [n]
  have h0 := centered_bound W lam hc hl (fun i => x i-a) (fun i => y i-b) hz
  have happ : ∀ i, applyW W (fun j => y j-b) i = applyW W y i - b := by
    intro i
    simp only [applyW,mul_sub,sum_sub_distrib,← sum_mul,hr.1 i,one_mul]
  have hsum : ∑ i, applyW W y i = ∑ j, y j := by
    simp only [applyW]
    rw [sum_comm]
    simp only [← sum_mul,hr.2,one_mul]
  have hxy : (∑ i, (x i-a) * (applyW W y i-b)) =
      (∑ i, x i * applyW W y i) - b * (∑ i, x i) - a * (∑ i, y i) + n*a*b := by
    have hh : ∑ _i : I, a*b = n*a*b := by simp [n,mul_assoc]
    rw [← hsum,mul_sum,mul_sum,← hh,← sum_sub_distrib,← sum_sub_distrib,← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  simp only [happ,hxy,centered_sq] at h0
  rw [← ha,← hb] at h0 ⊢
  change 2 * ∑ i, x i * applyW W y i ≤
        lam * ((∑ i, (x i)^2) + ∑ i, (y i)^2) +
        (1-lam) / n * ((n*a)^2 + (n*b)^2)
  have hs : (1-lam) / n * ((n*a)^2 + (n*b)^2) =
      (1-lam) * n * (a^2 + b^2) := by field_simp
  rw [hs]
  change 2 * ((∑ i, x i * applyW W y i) - b * (n*a) - a * (n*b) + n*a*b) ≤
    lam * (((∑ i, x i^2) - 2*a*(n*a) + n*a^2) +
           ((∑ i, y i^2) - 2*b*(n*b) + n*b^2)) at h0
  linarith [mul_nonneg hn.le (sq_nonneg (a-b))]

def normTotal (x : I → K → ℝ) : ℝ := ∑ t, ∑ i, (x i t)^2
def centroidSq (x : I → K → ℝ) : ℝ := ∑ t, (∑ i, x i t)^2
def edgeSum (x y : I → K → ℝ) : ℝ :=
  ∑ t, ∑ i, x i t * applyW W (fun j => y j t) i

theorem spectral_lift [Nonempty I] (hr : Regular W) (hc : Contraction W lam)
    (hl : 0 < lam) (x y : I → K → ℝ) :
    2 * edgeSum W x y ≤
        lam*(normTotal x + normTotal y) +
        (1-lam) / Fintype.card I * (centroidSq x + centroidSq y) := by
  have hh := sum_le_sum (s:=univ)
    (fun t _ => spectral_scalar W lam hr hc hl (fun i => x i t) (fun i => y i t))
  simp only [sum_add_distrib,← mul_sum] at hh
  exact hh

#print axioms centered_bound
#print axioms spectral_scalar
#print axioms spectral_lift
end Reused
end

/- Original module: Obstruction -/
section
/- The finite combinatorial obstruction, conditional on the Pauli mass,
product-state packing, centroid identity and the flip probe bound. -/
namespace Reused
open Finset
variable {I K P : Type*} [Fintype I] [Fintype K] [Fintype P]

noncomputable def retainAt (L : ℕ) := (1/3:ℝ) ^ (1/(L:ℝ))

structure SideData (x : I → K → ℝ) (L : ℕ) (w : I → P → ℝ) (k : P → ℕ) : Prop where
  unit : ∀ i, ∑ t, (x i t)^2 = 1
  pos : ∀ i p, 0 ≤ w i p
  mass : ∀ i, ∑ p, w i p = (Fintype.card I:ℝ) - 1
  pack : ∀ i, ∑ p, w i p * (1/3:ℝ)^(k p) ≤ 1
  row : ∀ i, ∑ j, ∑ t, x i t * x j t =
    1 + ∑ p, w i p * (retainAt L)^(k p)

theorem total_unit (x : I → K → ℝ) (hx : ∀ i, ∑ t, (x i t)^2 = 1) :
    normTotal x = (Fintype.card I:ℝ) := by
  unfold normTotal
  rw [sum_comm]
  simp [hx]

theorem side_bound (x : I → K → ℝ) (L : ℕ) (w : I → P → ℝ) (k : P → ℕ)
    (h : SideData x L w k) (hL : 1 ≤ L)
    (hN : (3:ℝ)^L ≤ (Fintype.card I:ℝ)-1) :
    centroidSq x ≤ (Fintype.card I:ℝ)^2 / 2 := by
  let n := (Fintype.card I:ℝ)
  have hfour : 4 ≤ n := by
    have h₃ := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 3) hL
    dsimp only [n]
    linarith
  have hmass : 0 < n-1 := by linarith
  have h₁ : (1:ℝ) ≤ (L:ℝ) := by exact_mod_cast hL
  have h₂ := third_retention (n-1) L hL hN
  have hrow : ∀ i, ∑ j, ∑ t, x i t * x j t ≤ n/2 := by
    intro i
    have he := weighted_retention univ (w i) k (n-1) (1/(L:ℝ))
      (fun p _ => h.pos i p) hmass (h.mass i) (h.pack i) (by positivity)
      ((div_le_iff₀ (by linarith : (0:ℝ) < L)).mpr (by linarith))
    rw [h.row]
    unfold retainAt
    linarith [mul_le_mul_of_nonneg_left h₂ hmass.le]
  have hb := sum_le_sum (s:=univ) (fun i _ => hrow i)
  have heq : (∑ i, ∑ j, ∑ t, x i t * x j t) = centroidSq x := by
    unfold centroidSq
    simp_rw [show ∀ i, (∑ j, ∑ t, x i t * x j t) =
      ∑ t, ∑ j, x i t * x j t from fun i => sum_comm]
    rw [sum_comm]
    simp only [← mul_sum,← sum_mul,pow_two]
  rw [heq,sum_const,card_univ,nsmul_eq_mul] at hb
  dsimp only [n] at hb
  linarith

theorem expansion_loss [Nonempty I] (W : I → I → ℝ) (lam : ℝ)
    (hr : Regular W) (hc : Contraction W lam)
    (hl : 0 < lam) (hl' : lam ≤ 9/10)
    (x y : I → K → ℝ) (L : ℕ) (u v : I → P → ℝ) (k : P → ℕ)
    (hx : SideData x L u k) (hy : SideData y L v k) (hL : 1 ≤ L)
    (hN : (3:ℝ)^L ≤ (Fintype.card I:ℝ)-1) :
    (1:ℝ)/20 ≤ 1 - edgeSum W x y / Fintype.card I := by
  have hxx := side_bound x L u k hx hL hN
  have hyy := side_bound y L v k hy hL hN
  have hs := spectral_lift W lam hr hc hl x y
  rw [total_unit x hx.unit,total_unit y hy.unit] at hs
  have hn : (0:ℝ) < Fintype.card I := by positivity
  have hxy : centroidSq x + centroidSq y ≤ (Fintype.card I:ℝ)^2 := by linarith
  have hj := mul_le_mul_of_nonneg_left hxy
    (show 0 ≤ (1-lam)/(Fintype.card I:ℝ) by exact div_nonneg (by linarith) hn.le)
  rw [show (1-lam)/(Fintype.card I:ℝ) * (Fintype.card I:ℝ)^2 =
     (1-lam) * Fintype.card I by field_simp] at hj
  rw [le_sub_comm, div_le_iff₀ hn]
  linarith [mul_le_mul_of_nonneg_right hl' hn.le]

/- Allows d up to 16, and one quarter of the price to carry the tagged
tests. The remaining cases just have a better constant. -/
theorem width_barrier (L : ℕ) (hL : 1 ≤ L) (err width flip loss : ℝ)
    (he : err ≤ 1/65536) (hw : 0 ≤ width) (hf : 0 ≤ flip)
    (hlo : 1/20 ≤ loss)
    (hpr : loss ≤ 512 * (2*err + (1-retainAt L)*width) + (1-retainAt L)*flip) :
    (L:ℝ) / 64 ≤ 512*width + flip := by
  have hprice := noise_price L hL
  change (1-retainAt L)*L ≤ 2 at hprice
  have hl : (0:ℝ) ≤ L := by positivity
  have hn : (0:ℝ) ≤ 512*width + flip := by positivity
  linarith [mul_le_mul_of_nonneg_right (hlo.trans hpr) hl,
    mul_le_mul_of_nonneg_right he hl, mul_le_mul_of_nonneg_right hprice hn]

#print axioms total_unit
#print axioms side_bound
#print axioms expansion_loss
#print axioms width_barrier
end Reused
end

/- Original module: Packing -/
section
/- A derivation of the product-state packing inequality. I indexes
qubits, J indexes anticommuting signs. E is the realification of the
Hilbert space. The only inputs about the representation are the sign
relations and the usual product-state expectation formula. -/
namespace Reused
open Finset
variable {I J E : Type*} [Fintype I] [Fintype J]
  [SeminormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem bessel_signs (A : J → E → E)
    (hs : ∀ j u v, inner ℝ (A j u) v = inner ℝ u (A j v))
    (hi : ∀ j v, ‖A j v‖ = ‖v‖)
    (ha : ∀ j k, j ≠ k → ∀ v, A j (A k v) = -(A k (A j v)))
    (x : E) (hx : ‖x‖ = 1) :
    ∑ j, (inner ℝ (A j x) x)^2 ≤ 1 := by
  have ho : Orthonormal ℝ (fun j => A j x) := by
    refine ⟨fun j => (hi j x).trans hx, ?_⟩
    intro j k hjk
    have hr := hs j x (A k x)
    rw [ha j k hjk x,inner_neg_right,← hs k x (A j x),real_inner_comm (A j x)] at hr
    linarith
  simpa only [Real.norm_eq_abs,sq_abs,hx,one_pow] using
    (ho.sum_inner_products_le (s:=univ) x)

/-- Label zero is identity. Labels 1, 2 and 3 are the three axes.
Consecutive pairs of samples are their two eigenstates. -/
def localMean (p : Fin 4) (s : Fin 6) : ℝ :=
  if p.val = 0 then 1 else if p.val = 1 + s.val/2 then
    (if s.val%2 = 0 then 1 else -1) else 0

theorem local_gram (p r : Fin 4) :
    ∑ s : Fin 6, (1/6:ℝ) * localMean p s * localMean r s =
      if p = r then (1/3:ℝ)^(if p = 0 then 0 else 1 : ℕ) else 0 := by
  fin_cases p <;> fin_cases r <;> norm_num [Fin.sum_univ_succ,localMean]

noncomputable def sampleWt (_x : I → Fin 6) : ℝ := ∏ _i : I, (1/6:ℝ)
noncomputable def mon (p : I → Fin 4) (x : I → Fin 6) : ℝ :=
  ∏ i, localMean (p i) (x i)
def weightOf (p : I → Fin 4) : ℕ := ∑ i, if p i = 0 then 0 else 1

variable [DecidableEq I]

theorem samples_sum :
    ∑ x : I → Fin 6, sampleWt x = 1 := by
  simp [sampleWt]

theorem product_gram (p r : I → Fin 4) :
    ∑ x : I → Fin 6, sampleWt x * mon p x * mon r x =
      if p = r then (1/3:ℝ)^(weightOf p) else 0 := by
  classical
  have h := Fintype.prod_sum
    (fun (i : I) (s : Fin 6) => (1/6:ℝ) * localMean (p i) s * localMean (r i) s)
  simp only [local_gram,prod_mul_distrib] at h
  change (∑ x : I → Fin 6, (∏ _i : I, (1/6:ℝ)) *
    (∏ i, localMean (p i) (x i)) * ∏ i, localMean (r i) (x i)) = _
  rw [← h]
  split
  · rename_i hp
    subst r
    simp only [ite_true,weightOf,Finset.prod_pow_eq_pow_sum]
  · rename_i hp
    obtain ⟨i,hi⟩ := Function.ne_iff.mp hp
    exact prod_eq_zero (mem_univ i) (by simp [hi])

theorem sample_second_moment (c : (I → Fin 4) → ℝ) :
    ∑ x, sampleWt x * (∑ p, c p * mon p x)^2 =
      ∑ p, c p ^ 2 * (1/3:ℝ)^(weightOf p) := by
  classical
  have h₁ : ∀ x, sampleWt x * (∑ p, c p * mon p x)^2 =
      ∑ p, ∑ r, (c p * c r) * (sampleWt x * mon p x * mon r x) := by
    intro x
    rw [pow_two,sum_mul,mul_sum]
    apply sum_congr rfl
    intro p _
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun r _ => by ring
  simp_rw [h₁]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [sum_comm]
  simp_rw [← mul_sum,product_gram]
  simp [pow_two]

theorem product_packing (A : J → E → E)
    (hs : ∀ j u v, inner ℝ (A j u) v = inner ℝ u (A j v))
    (hi : ∀ j v, ‖A j v‖ = ‖v‖)
    (ha : ∀ j k, j ≠ k → ∀ v, A j (A k v) = -(A k (A j v)))
    (v : (I → Fin 6) → E) (hv : ∀ x, ‖v x‖ = 1)
    (c : J → (I → Fin 4) → ℝ)
    (hexp : ∀ j x, inner ℝ (A j (v x)) (v x) = ∑ p, c j p * mon p x) :
    ∑ p, (∑ j, (c j p)^2) * (1/3:ℝ)^(weightOf p) ≤ 1 := by
  simp_rw [sum_mul]
  rw [sum_comm]
  simp_rw [← sample_second_moment,← hexp]
  rw [sum_comm,← samples_sum (I:=I)]
  apply sum_le_sum
  intro x _
  rw [← mul_sum]
  exact mul_le_of_le_one_right (by unfold sampleWt; positivity)
    (bessel_signs A hs hi ha (v x) (hv x))

#print axioms bessel_signs
#print axioms local_gram
#print axioms samples_sum
#print axioms product_gram
#print axioms sample_second_moment
#print axioms product_packing
end Reused
end

/- Original module: Characters -/
section
/- Fourier extraction for a matching picked after a cut. A is the
observable algebra regarded as a real algebra. The pairing B is typically
the normalized real trace b(X,Y)=tr(X(Y-DY)). Invariance is needed only
for the flips in the chosen subset S. No commutativity is needed for
the cancellation. Positivity of the physical probe is separate. -/
namespace Reused
open Finset
variable {I A : Type*} [DecidableEq I] [Ring A] [Algebra ℝ A]
variable (Y : I → A) (T : I → A ≃ₐ[ℝ] A)

def Grade (S : Finset I) : Prop :=
  ∀ i ∈ S, ∀ j, T i (Y j) = if i = j then -Y j else Y j

noncomputable def monomial (U : Finset I) : A := (U.toList.map Y).prod

theorem flip_list (S : Finset I) (hg : Grade Y T S) {i : I} (hi : i ∈ S)
    (l : List I) (hl : l.Nodup) :
    T i (l.map Y).prod = if i ∈ l then -(l.map Y).prod else (l.map Y).prod := by
  induction l with
  | nil => simp
  | cons j l ih =>
    rw [List.nodup_cons] at hl
    rw [List.map_cons,List.prod_cons,map_mul,hg i hi j,ih hl.2]
    by_cases h : i = j
    · subst j
      simp [hl.1]
    · by_cases h' : i ∈ l <;> simp [h,h']

theorem flip_monomial (S : Finset I) (hg : Grade Y T S) {i : I} (hi : i ∈ S)
    (U : Finset I) :
    T i (monomial Y U) = if i ∈ U then -monomial Y U else monomial Y U := by
  simpa only [monomial,mem_toList] using flip_list Y T S hg hi U.toList U.nodup_toList

variable (B : A →ₗ[ℝ] A →ₗ[ℝ] ℝ)

theorem distinct_grades_vanish (S : Finset I) (hg : Grade Y T S)
    (hb : ∀ i ∈ S, ∀ a b, B (T i a) (T i b) = B a b)
    (hu : ∀ b, B 1 b = 0) {U : Finset I} (hU : U ⊆ S) {j : I} (hne : U ≠ {j}) :
    B (monomial Y U) (Y j) = 0 := by
  by_cases hem : U = ∅
  · subst U
    simp [monomial,hu]
  have hbad : ∃ i ∈ U, i ≠ j := by
    by_contra! h
    obtain ⟨i,hi⟩ := nonempty_iff_ne_empty.mpr hem
    have hj := h i hi
    subst i
    apply hne
    ext k
    simp only [mem_singleton]
    exact ⟨h k,fun hk => hk.symm ▸ hi⟩
  obtain ⟨i,hi,hij⟩ := hbad
  have hf := hb i (hU hi) (monomial Y U) (Y j)
  rw [flip_monomial Y T S hg (hU hi),ite_eq_left hi,hg i (hU hi) j,ite_eq_right hij,
      map_neg,LinearMap.neg_apply] at hf
  linarith

theorem probe_extract (S : Finset I) (hg : Grade Y T S)
    (hb : ∀ i ∈ S, ∀ a b, B (T i a) (T i b) = B a b)
    (hu : ∀ b, B 1 b = 0) (j : I) :
    B (∑ U ∈ S.powerset, monomial Y U) (Y j) =
      if j ∈ S then B (Y j) (Y j) else 0 := by
  rw [map_sum,LinearMap.sum_apply]
  by_cases h : j ∈ S
  · rw [ite_eq_left h,sum_eq_single_of_mem {j} (by simp [h])]
    · simp [monomial]
    · exact fun U hU hne => distinct_grades_vanish Y T B S hg hb hu (mem_powerset.mp hU) hne
  · rw [ite_eq_right h]
    apply sum_eq_zero
    intro U hU
    exact distinct_grades_vanish Y T B S hg hb hu (mem_powerset.mp hU)
      (by intro he; subst U; simp [h] at hU)

theorem probe_sum (S E : Finset I) (hsub : S ⊆ E) (hg : Grade Y T S)
    (hb : ∀ i ∈ S, ∀ a b, B (T i a) (T i b) = B a b)
    (hu : ∀ b, B 1 b = 0) :
    B (∑ U ∈ S.powerset, monomial Y U) (∑ j ∈ E, Y j) =
       ∑ j ∈ S, B (Y j) (Y j) := by
  rw [map_sum]
  simp_rw [probe_extract Y T B S hg hb hu]
  rw [← sum_filter,filter_mem_eq_inter,inter_eq_right.mpr hsub]

#print axioms probe_sum
#print axioms flip_list
#print axioms flip_monomial
#print axioms distinct_grades_vanish
#print axioms probe_extract
end Reused
end

/- Original module: Interpolation -/
section
/- Finite interpolation and storage exponent in the common-decoder bound.
The weights are the squared Pauli coefficients times word probabilities.
A missing mass can occur for a channel decoding outside the input sector. -/
namespace Reused
open Finset

theorem padded_jensen {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (a bound : ℝ)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i) (hb : ∑ i ∈ s, w i * x i ≤ bound)
    (ha : 0 < a) (ha' : a ≤ 1) :
    (∑ i ∈ s, w i * (x i)^a) ≤ bound^a := by
  have hmem : ∀ i ∈ s, x i ∈ Set.Ici (0:ℝ) := hx
  have hsum : 1-(∑ i ∈ s, w i) + ∑ i ∈ s, w i = 1 := by ring
  have hj := (Real.concaveOn_rpow ha.le ha').map_add_sum_le h0 hsum hmem
    (sub_nonneg.mpr h1) (show (0:ℝ) ∈ Set.Ici 0 by simp)
  simp only [smul_eq_mul,Real.zero_rpow ha.ne',mul_zero,zero_add] at hj
  exact hj.trans (Real.rpow_le_rpow
    (sum_nonneg fun i hi => mul_nonneg (h0 i hi) (hx i hi)) hb ha.le)

theorem cancel_overhead (b h : ℝ) (k : ℕ) (hk : b ≤ k) (hh : 5 ≤ h) :
    (2:ℝ)^b * (((2:ℝ)^(-h))^k)^(5/h) ≤ (1/2:ℝ)^(4*k) := by
  have hp : 0 < h := by linarith
  rw [← Real.rpow_mul_natCast (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2),
    ← Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  rw [one_div,inv_pow,← Real.rpow_natCast,← Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
  apply Real.rpow_le_rpow_of_exponent_le (by norm_num)
  have hcalc : -h * k * (5/h) = -5 * (k:ℝ) := by field_simp
  rw [hcalc]
  push_cast
  linarith

theorem response_half {ι : Type*} (s : Finset ι) (w x : ι → ℝ) (a b h : ℝ)
    (k : ℕ) (hk : 0 < k) (hbk : b ≤ k) (hh : 5 ≤ h)
    (h0 : ∀ i ∈ s, 0 ≤ w i) (h1 : ∑ i ∈ s, w i ≤ 1)
    (hx : ∀ i ∈ s, 0 ≤ x i)
    (hmoment : ∑ i ∈ s, w i * x i ≤ ((2:ℝ)^(-h))^k)
    (hchoi : |a|^(4*k) ≤ 2^b * ∑ i ∈ s, w i * (x i)^(5/h)) :
    |a| ≤ 1/2 := by
  have hp : 0 < h := by linarith
  have hj := padded_jensen s w x (5/h) _ h0 h1 hx hmoment
    (by positivity) ((div_le_iff₀ hp).mpr (by linarith))
  have ha := (hchoi.trans (mul_le_mul_of_nonneg_left hj
    (by positivity : (0:ℝ) ≤ 2^b))).trans (cancel_overhead b h k hbk hh)
  by_contra! hbad
  exact (not_lt.mpr ha) (pow_lt_pow_left₀ hbad (by norm_num) (by positivity))

theorem channel_noise_price (h : ℝ) (_hh : 5 ≤ h) :
    1 - (1/3:ℝ)^(5/(2*h)) ≤ 5*Real.log 3/(2*h) := by
  rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 1/3),one_div (3:ℝ),Real.log_inv]
  have hu := Real.add_one_le_exp (-Real.log 3 * (5/(2*h)))
  rw [show -Real.log 3 * (5/(2*h)) = -(5*Real.log 3/(2*h)) by ring] at hu ⊢
  linarith

#print axioms padded_jensen
#print axioms cancel_overhead
#print axioms response_half
#print axioms channel_noise_price
end Reused
end

/- Original module: WordMoment -/
section
/- Scalar identities behind the partial-transpose and moment estimates.
The operator factorization and the application of the positive product
state to the even exponential series remain hypotheses in the paper. -/
namespace Reused
open Complex

def crossings : ℕ → ℕ
  | 0 => 0
  | n+1 => crossings n + n

theorem count_swaps (r : ℕ) : 2 * crossings r = r * (r - 1) := by
  induction r with
  | zero => rfl
  | succ n ih =>
    rw [crossings,Nat.add_sub_cancel,Nat.mul_add,ih]
    cases n with
    | zero => decide
    | succ n => rw [Nat.add_sub_cancel]; ring

theorem reversal_sign (r : ℕ) :
    (-1:ℝ)^(crossings r) = ((1-I) * I^r).re := by
  induction r using Nat.twoStepInduction with
  | zero => simp [crossings]
  | one => simp [crossings,Complex.mul_re]
  | more n h₀ _ =>
    rw [crossings,crossings,show crossings n + n + (n+1) =
      crossings n + (2*n+1) by omega, pow_add, pow_add (-1:ℝ) (2*n),
      pow_mul,show (-1:ℝ)^2 = 1 by norm_num,one_pow,pow_one,h₀]
    rw [pow_add,Complex.I_sq,← mul_assoc]
    simp

theorem complex_factor (z : ℂ) :
    (((1-I)*z).re)^2 ≤ 2*(z.re^2+z.im^2) := by
  simp only [mul_re,sub_re,sub_im,one_re,one_im,I_re,I_im]
  nlinarith [sq_nonneg (z.re-z.im)]

theorem moment_constant :
    4 * Real.sqrt 2 * Real.exp 1 ≤ 16 := by
  have hh : Real.sqrt 2 ≤ 29/20 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have he : Real.exp 1 ≤ 11/4 := by linarith [Real.exp_one_lt_d9]
  calc
    _ ≤ 4 * (29/20:ℝ) * (11/4:ℝ) := by gcongr
    _ ≤ _ := by norm_num

theorem even_moment_bound (k L : ℕ) (n moment : ℝ)
    (hk : 0 < k) (hl : L ≤ k) (hn : 0 < n)
    (ht : moment * (n*k)^k ≤
      ((2*k).factorial:ℝ) * (Real.sqrt 2)^L * Real.exp k) :
    moment ≤ (16*k/n)^k := by
  have hf : ((2*k).factorial:ℝ) ≤ ((2:ℝ)*k)^(2*k) := by
    exact_mod_cast Nat.factorial_le_pow (2*k)
  have hs : 1 ≤ Real.sqrt 2 := by
    rw [Real.le_sqrt (by norm_num) (by norm_num)]
    norm_num
  have hx : Real.exp (k:ℝ) = (Real.exp 1)^k := by
    simp
  apply le_of_mul_le_mul_right _ (show 0 < (n*(k:ℝ))^k by positivity)
  calc
    _ ≤ ((2*k).factorial:ℝ) * (Real.sqrt 2)^L * Real.exp k := ht
    _ ≤ ((2:ℝ)*k)^(2*k) * (Real.sqrt 2)^k * (Real.exp 1)^k := by
      rw [hx]
      gcongr
    _ = (4 * Real.sqrt 2 * Real.exp 1 * (k:ℝ)^2)^k := by
      rw [pow_mul, ← mul_pow, ← mul_pow]; congr 1; ring
    _ ≤ (16 * (k:ℝ)^2)^k := by
      exact pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right moment_constant (sq_nonneg _)) _
    _ = (16*k/n)^k * (n*k)^k := by
      rw [← mul_pow,← mul_assoc,div_mul_cancel₀ _ hn.ne']
      ring

#print axioms count_swaps
#print axioms reversal_sign
#print axioms complex_factor
#print axioms moment_constant
#print axioms even_moment_bound
end Reused
end

/- Original module: Margin -/
section
/- The small-syndrome margin. Substituting expectation values on each
unit vector into sector_sandwich yields both operator inequalities. -/
namespace Reused

theorem survival_product (x : ℝ) (_hx : 0 ≤ x) (hu : x ≤ 1) (j : ℕ) :
    (1-x)^j * (1 + j*x) ≤ 1 := by
  induction j with
  | zero => simp
  | succ j ih =>
    rw [pow_succ, Nat.cast_succ, mul_assoc]
    have h : (1-x) * (1+((j:ℝ)+1)*x) ≤ 1+j*x := by
      linarith [mul_nonneg (by positivity : (0:ℝ) ≤ j+1) (sq_nonneg x)]
    exact (mul_le_mul_of_nonneg_left h (pow_nonneg (by linarith) j)).trans ih

theorem walk_margin (x : ℝ) (hx : 0 ≤ x) (hu : x ≤ 1) (j : ℕ) :
    min (j*x/2) (1/2) ≤ 1 - (1-x)^j := by
  have hj := survival_product x hx hu j
  have hz : 0 ≤ (j:ℝ)*x := by positivity
  have hd : 0 < 1+(j:ℝ)*x := by positivity
  rw [le_sub_comm]
  apply le_trans ((le_div_iff₀ hd).mpr hj)
  rw [div_le_iff₀ hd]
  by_cases h : (j:ℝ)*x ≤ 1
  · rw [min_eq_left (by linarith)]
    nlinarith [mul_nonneg hz (sub_nonneg.mpr h)]
  · rw [min_eq_right (by linarith)]
    linarith

theorem primary_estimate (q : ℕ) (hq : 1 ≤ q) (u v a L eta err : ℝ)
    (hp : 0 ≤ u) (hup : u ≤ 1) (hv : v ≤ 2*u)
    (hl : 0 ≤ L) (_he : 0 ≤ eta) (hbig : 16*L ≤ q*eta)
    (ha : a ≤ 2*q*u) (has : a ≤ eta/8)
    (herr : err ≤ a+(1-u)^q * L*v) :
    err ≤ min ((2*q+2*L)*u) (eta/4) := by
  have hu : 0 ≤ 1-u := by linarith
  have ht : 0 ≤ (1-u)^q := by positivity
  have hb := mul_le_mul_of_nonneg_left hv (mul_nonneg ht hl)
  have hlow : (1-u)^q ≤ 1 := pow_le_one₀ hu (by linarith)
  have hprice := survival_product u hp hup q
  have hpay : (1-u)^q * (q:ℝ) * u ≤ 1 := by linarith
  have hsmall : (1-u)^q * L*(2*u) ≤ eta/8 := by
    apply le_of_mul_le_mul_left _ (show (0:ℝ) < q by exact_mod_cast (show 0 < q by omega))
    linarith [mul_le_mul_of_nonneg_left hpay hl]
  apply le_min
  · linarith [mul_le_mul_of_nonneg_right hlow (mul_nonneg hl hp)]
  · linarith

theorem margin_suffices (eta C u H F err : ℝ) (he : 0 ≤ eta)
    (hu : 0 ≤ u) (hh : 4*C ≤ eta*H)
    (hF : min (H*u/2) (1/2) ≤ F)
    (her : err ≤ min (C*u) (eta/4)) : err ≤ eta*F/2 := by
  obtain ⟨h₁,h₂⟩ := le_min_iff.mp her
  rcases min_le_iff.mp hF with h | h
  · linarith [mul_le_mul_of_nonneg_right hh hu,mul_le_mul_of_nonneg_left h he]
  · linarith [mul_le_mul_of_nonneg_left h he]

theorem sector_sandwich (eta C u H F err cost direct reserve : ℝ)
    (he : 0 ≤ eta) (he' : eta ≤ 1) (hu : 0 ≤ u) (hh : 4*C ≤ eta*H)
    (hF : min (H*u/2) (1/2) ≤ F)
    (her : err ≤ min (C*u) (eta/4))
    (hd : |direct-cost| ≤ err)
    (hlo : F/2 ≤ reserve) (hhi : reserve ≤ 1-F/2) :
    (1-eta)*cost ≤ (1-eta)*direct + eta*reserve ∧
    (1-eta)*direct + eta*reserve ≤ (1-eta)*cost + eta := by
  have h₀ := margin_suffices eta C u H F err he hu hh hF her
  have h₁ := (abs_le.mp hd).1
  have h₂ := (abs_le.mp hd).2
  have hn := mul_nonneg he ((abs_nonneg _).trans hd)
  have hp := sub_nonneg.mpr he'
  constructor
  · linarith [mul_le_mul_of_nonneg_left h₁ hp,mul_le_mul_of_nonneg_left hlo he]
  · linarith [mul_le_mul_of_nonneg_left h₂ hp,mul_le_mul_of_nonneg_left hhi he]

#print axioms survival_product
#print axioms walk_margin
#print axioms primary_estimate
#print axioms margin_suffices
#print axioms sector_sandwich
end Reused
end

/- Original module: Example -/
section
/- Exact constants for the diagonal square control and the five-run
test. The local spectra and commuting-sector tensor calculation are
proved separately, not assumptions about the verifier promise. -/
namespace Reused

noncomputable def low : ℝ := (10-3*Real.sqrt 10)/20
noncomputable def gap : ℝ := Real.sqrt 10/10

theorem square_constants :
    256/10000 < low ∧ low < 26/1000 ∧ 316/1000 < gap := by
  have h : 316/100 < Real.sqrt 10 := by
    rw [Real.lt_sqrt (by norm_num)];norm_num
  have h' : Real.sqrt 10 < 31625/10000 := by
    rw [Real.sqrt_lt (by norm_num) (by norm_num)];norm_num
  unfold low gap
  constructor
  · linarith
  · constructor <;> linarith

theorem run_yes (x : ℝ) (hx : x ≤ (127/128)*low + 1/128) :
    x < 34/1000 ∧ 1/16 + (15/16)*5*x < 222/1000 := by
  have he := square_constants.2.1
  constructor <;> linarith

theorem run_no (eta : ℝ) (h : eta ≤ 1/100) :
    (704/1000:ℝ) < (1-eta)*(15/16)*(1-(385/512)^5) := by linarith

theorem defects :
    1/4 < (1:ℝ)-(1-(127/128)*(low+gap/10))^5 := by
  obtain ⟨h,h',hh⟩ := square_constants
  have hf : gap ≤ 1 := by
    unfold gap
    have hl : Real.sqrt 10 ≤ 10 := by rw [Real.sqrt_le_iff]; norm_num
    linarith
  have hpos : 0 ≤ 1-(127/128)*(low+gap/10) := by linarith
  have hupper : 1-(127/128)*(low+gap/10) ≤
      1-(127/128)*((256/10000:ℝ)+(316/1000)/10) := by linarith
  have hx := pow_le_pow_left₀ hpos hupper 5
  linarith

theorem success_mass (x a prob : ℝ)
    (hx : x ≤ 222/1000)
    (ha : (99/100)*(15/16)*a ≤ x)
    (hp : (1-prob)/4 ≤ a) : 4/100 < prob := by linarith

#print axioms square_constants
#print axioms run_yes
#print axioms run_no
#print axioms defects
#print axioms success_mass
end Reused
end
