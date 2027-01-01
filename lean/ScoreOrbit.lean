import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Hermitian
import Mathlib.Data.Finset.Powerset
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum
import Mathlib.Analysis.SpecialFunctions.Trigonometric.InverseDeriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.Real.Pi.Bounds
namespace ScoreOrbit
open Finset

def markL (n : ℕ) : ℤ :=
  80073225864+60912109674*9^n-5869470600*81^n
def markR (n : ℕ) : ℤ :=
  68144593032+64575529317*9^n-12105045000*81^n

theorem nine_four (n : ℕ) : ∃ k : ℤ, (9:ℤ)^n=4*k+1 := by
  induction n with
  | zero => exact ⟨0,by norm_num⟩
  | succ n ih =>
    obtain ⟨k,e⟩ := ih
    exact ⟨9*k+2,by rw [pow_succ,e]; ring⟩

theorem mark_mod_four (n : ℕ) : markL n % 4=2 ∧ markR n % 4=1 := by
  unfold markL markR
  obtain ⟨k,e⟩ := nine_four n
  rw [e]
  omega

theorem separate (n : ℕ) : markL n≠0 ∧ markR n≠0 ∧ markL n≠markR n := by
  have := mark_mod_four n
  omega

noncomputable def normalizer (n : ℕ) : ℝ := (-9/16:ℝ)^n/2^29

theorem scaled_separate (n : ℕ) :
    normalizer n * (markL n : ℝ)≠0 ∧ normalizer n * (markR n : ℝ)≠0 ∧
    normalizer n * ((markL n : ℝ) - markR n)≠0 := by
  have a : normalizer n≠0 := by unfold normalizer; apply div_ne_zero (pow_ne_zero _ _) (by norm_num); norm_num
  obtain ⟨l,r,e⟩ := separate n
  exact ⟨mul_ne_zero a (by exact_mod_cast l),mul_ne_zero a (by exact_mod_cast r),
    mul_ne_zero a (sub_ne_zero.mpr (by exact_mod_cast e))⟩

theorem nearest_side (T j k : ℕ) (a : 0<j) (b : j<k) (c : k≤T) :
    let d := min (j-1) (T-k)
    (j-1=d ∨ T-k=d) ∧ d<T-j ∧ d<k-1 ∧ 2*d+2≤T := by
  dsimp
  omega

theorem first_hit (T j k : ℕ) (a : 0<j) (b : j<k) (c : k≤T) :
    let d := min (j-1) (T-k)
    normalizer d*((if j-1=d then (markL d : ℝ) else 0) -
      (if T-k=d then (markR d : ℝ) else 0)) ≠ 0 := by
  dsimp
  obtain ⟨l,r,e⟩ := scaled_separate (min (j-1) (T-k))
  split_ifs with h g
  · exact e
  · simpa using l
  · simpa using r
  · have w := nearest_side T j k a b c
    dsimp at w
    tauto

theorem first_two :
    normalizer 0*markL 0=67557932469/268435456 ∧
    normalizer 0*markR 0=120615077349/536870912 ∧
    3*(normalizer 0*markR 0)=361845232047/536870912 ∧
    normalizer 1*markL 1= -687847924485/4294967296 ∧
    normalizer 1*markR 1=2980658593035/8589934592 := by
  norm_num [normalizer,markL,markR]

theorem one_site_controls :
    2*((9:ℝ)-117/25)/256/5^2=27/20000 ∧
    2*((9:ℝ)-117/25)/256/6^2=3/3200 := by
  norm_num

#print axioms nine_four
#print axioms mark_mod_four
#print axioms separate
#print axioms scaled_separate
#print axioms nearest_side
#print axioms first_hit
#print axioms first_two
#print axioms one_site_controls
end ScoreOrbit


namespace ScoreOrbit
open Finset

noncomputable def price (T v : ℝ) :=
  1/(3*(T+2))+2*(v+1)/(3*(T+1)*(T+2)^2)

noncomputable def sqprice (T v : ℝ) := 3*(price T v)^2

theorem price_lower {T v : ℝ} (h : 0≤T) (k : 0≤v) :
    1/(3*(T+2))<price T v := by
  unfold price
  exact lt_add_of_pos_right _ (by positivity)

theorem price_unit {T w : ℝ} (h : 0≤T) (s : w=(T+1)*(T+2)/2) :
    3*((T+1)/(3*(T+2))+2*w/(3*(T+1)*(T+2)^2))=1 := by
  rw [s]
  have a : 0<T+1 := by linarith
  have b : 0<T+2 := by linarith
  field_simp
  ring

theorem step_price {T v : ℝ} (h : 0≤T) (k : 0≤v) :
    4/(3*(T+1)*(T+2)^3) < sqprice T (v+1)-sqprice T v := by
  have a : 0<T+1 := by linarith
  have b : 0<T+2 := by linarith
  have e : sqprice T (v+1)-sqprice T v =
      4/(3*(T+1)*(T+2)^3)+4*(2*v+3)/(3*(T+1)^2*(T+2)^4) := by
    unfold sqprice price
    field_simp
    ring
  rw [e]
  exact lt_add_of_pos_right _ (by positivity)

noncomputable def leftRate : ℝ := 92042099703/134217728
noncomputable def rightRate : ℝ := 92066495607/134217728

theorem price_rates : 685 < leftRate ∧ leftRate<rightRate ∧ rightRate<686 := by
  norm_num [leftRate,rightRate]

noncomputable def mixedFourth (β t l r f : ℝ) :=
    12*β^4*f+2*β^2/(1+t)^2*(leftRate*l+rightRate*r)

theorem rising_fourth {β t l r L R f g h : ℝ}
    (a : 0<β) (b : 0<t) (c : h<L-l) (d : h<R-r) (e : f≤g) :
    2*β^2/(1+t)^2*(leftRate+rightRate)*h <
      mixedFourth β t L R g-mixedFourth β t l r f := by
  obtain ⟨i,j,_⟩ := price_rates
  have z : 0<leftRate := by linarith
  have w : 0<rightRate := z.trans j
  have p : 0<2*β^2/(1+t)^2 := by positivity
  have q : 0≤12*β^4 := by positivity
  unfold mixedFourth
  linarith only [mul_le_mul_of_nonneg_left e q,
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left c z) p,
    mul_lt_mul_of_pos_left (mul_lt_mul_of_pos_left d w) p]

noncomputable def ends (T j : ℕ) : ℝ :=
  (if j=2 then normalizer 1*markL 1 else 0) +
  (if j=T-1 then normalizer 1*markR 1 else 0)

theorem end_monotone {T j k : ℕ} (a : 2≤j) (b : j<k) (c : k≤T-1) :
    ends T j ≤ ends T k := by
  unfold ends
  rw [ite_eq_right (show k≠2 by omega),ite_eq_right (show j≠T-1 by omega)]
  rw [first_two.2.2.2.1,first_two.2.2.2.2]
  split_ifs <;> norm_num

#print axioms price_lower
#print axioms price_unit
#print axioms step_price
#print axioms price_rates
#print axioms rising_fourth
#print axioms end_monotone
end ScoreOrbit

namespace ScoreOrbit
open Finset

variable {R : Type*} [Ring R] [Algebra ℝ R]
variable (tr : R →ₗ[ℝ] ℝ) (cyc : ∀ x y : R, tr (x*y)=tr (y*x))
include cyc

theorem trace_power2 (A B : R) :
    tr ((A+B)^2)=tr (A^2)+tr (B^2)+2*tr (A*B) := by
  have c0 := cyc A (B)
  have c1 := cyc B (A)
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, map_add] at *
  linarith only [c0,c1]

theorem trace_power3 (A B : R) :
    tr ((A+B)^3)=tr (A^3)+tr (B^3)+3*tr (A^2*B)+3*tr (A*B^2) := by
  have c0 := cyc A (A*B)
  have c1 := cyc A (B*A)
  have c2 := cyc A (B*B)
  have c3 := cyc B (A*A)
  have c4 := cyc B (A*B)
  have c5 := cyc B (B*A)
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, map_add, mul_assoc] at *
  linarith only [c0,c1,c2,c3,c4,c5]

theorem trace_power4 (A B : R) :
    tr ((A+B)^4)=tr (A^4)+tr (B^4)+4*tr (A^3*B)+4*tr (A*B^3)+
      4*tr (A^2*B^2)+2*tr (A*B*A*B) := by
  have c0 := cyc A (A*A*B)
  have c1 := cyc A (A*B*A)
  have c2 := cyc A (A*B*B)
  have c3 := cyc A (B*A*A)
  have c4 := cyc A (B*A*B)
  have c5 := cyc A (B*B*A)
  have c6 := cyc A (B*B*B)
  have c7 := cyc B (A*A*A)
  have c8 := cyc B (A*A*B)
  have c9 := cyc B (A*B*A)
  have c10 := cyc B (A*B*B)
  have c11 := cyc B (B*A*A)
  have c12 := cyc B (B*A*B)
  have c13 := cyc B (B*B*A)
  simp only [pow_succ, pow_zero, one_mul, add_mul, mul_add, map_add, mul_assoc] at *
  linarith only [c0,c1,c2,c3,c4,c5,c6,c7,c8,c9,c10,c11,c12,c13]

theorem cubic_shift (A B C : R)
    (h : tr (A^2*B)=tr (A^2*C)) (g : tr (A*B^2)=tr (A*C^2)) :
    tr ((A+B)^3)-tr ((A+C)^3)=tr (B^3)-tr (C^3) := by
  rw [trace_power3 tr cyc,trace_power3 tr cyc,h,g]
  ring

theorem quartic_shift (A B C : R)
    (h : tr (A^3*B)=tr (A^3*C)) (g : tr (A*B^3)=tr (A*C^3))
    (e : tr (A^2*B^2)=tr (A^2*C^2)) :
    tr ((A+B)^4)-tr ((A+C)^4)=tr (B^4)-tr (C^4)+
      2*(tr (A*B*A*B)-tr (A*C*A*C)) := by
  rw [trace_power4 tr cyc,trace_power4 tr cyc,h,g,e]
  ring

#print axioms trace_power2
#print axioms trace_power3
#print axioms trace_power4
#print axioms cubic_shift
#print axioms quartic_shift
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def exchange (v : E) (S : E ≃ₗᵢ[ℝ] E) : ℝ := ‖v-S v‖^2/4

theorem exchange_nonneg (v : E) (S : E ≃ₗᵢ[ℝ] E) : 0≤exchange v S := by
  unfold exchange
  positivity

theorem exchange_formula (v : E) (S : E ≃ₗᵢ[ℝ] E) :
    exchange v S = (‖v‖^2 - ⟪v,S v⟫_ℝ)/2 := by
  unfold exchange
  rw [norm_sub_sq_real,S.norm_map]
  ring

theorem exchange_dist (v : E) (S : E ≃ₗᵢ[ℝ] E) :
    ‖v-S v‖ = 2*Real.sqrt (exchange v S) := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (exchange_nonneg _ _)]
  unfold exchange
  ring

theorem odd_observable (v : E) (S : E ≃ₗᵢ[ℝ] E) (D : E →ₗ[ℝ] E)
    (symm : ∀ x y, ⟪x,D y⟫_ℝ=⟪D x,y⟫_ℝ)
    (anti : D (S v) = -S (D v)) :
    |⟪v,D v⟫_ℝ| ≤ ‖v-S v‖*‖D v‖ := by
  have h : 2*⟪v,D v⟫_ℝ=⟪v-S v,D v⟫_ℝ+⟪D (S v),v-S v⟫_ℝ := by
    rw [inner_sub_left,inner_sub_right,←symm (S v) v,←symm (S v) (S v),anti,
      inner_neg_right,S.inner_map_map]
    ring
  have c := abs_real_inner_le_norm (D (S v)) (v-S v)
  rw [anti,norm_neg,S.norm_map,mul_comm] at c
  have b := le_trans (abs_add_le _ _) (add_le_add (abs_real_inner_le_norm (v-S v) (D v)) c)
  rw [anti] at h
  rw [←h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at b
  linarith

theorem odd_young (v : E) (S : E ≃ₗᵢ[ℝ] E) (D : E →ₗ[ℝ] E)
    (symm : ∀ x y, ⟪x,D y⟫_ℝ=⟪D x,y⟫_ℝ)
    (anti : D (S v) = -S (D v)) {T : ℝ} (tp : 0<T) :
    ⟪v,D v⟫_ℝ ≤ T * exchange v S + ‖D v‖^2/T := by
  refine le_trans (le_abs_self _) (le_trans (odd_observable v S D symm anti) ?_)
  rw [exchange]
  field_simp
  nlinarith only [sq_nonneg (T*‖v-S v‖-2*‖D v‖)]

structure Probe (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  P : E →ₗ[ℝ] E
  symm : ∀ x y, ⟪x,P y⟫_ℝ=⟪P x,y⟫_ℝ
  proj : ∀ x, P (P x)=P x

namespace Probe
noncomputable def value (p : Probe E) (v : E) : ℝ := ‖p.P v‖^2

theorem expect (p : Probe E) (v : E) : ⟪v,p.P v⟫_ℝ=p.value v := by
  have g := p.symm v (p.P v)
  rwa [p.proj,real_inner_self_eq_norm_sq] at g

theorem contraction (p : Probe E) (v : E) : ‖p.P v‖≤‖v‖ := by
  have h := abs_real_inner_le_norm v (p.P v)
  rw [p.expect,value,abs_of_nonneg (sq_nonneg _)] at h
  nlinarith [norm_nonneg v]

theorem reflection (p : Probe E) (v : E) : ‖v-2 • p.P v‖=‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [two_smul, norm_sub_sq_real,inner_add_right,p.expect,value,norm_add_sq_real,
    real_inner_self_eq_norm_sq]
  ring

theorem diff_bound (p q : Probe E) (v : E) : ‖p.P v-q.P v‖≤‖v‖ := by
  have g := norm_sub_le (v-2 • q.P v) (v-2 • p.P v)
  rw [q.reflection,p.reflection] at g
  have e : (v-2 • q.P v)-(v-2 • p.P v)=(2:ℝ) • (p.P v-q.P v) := by
    simp only [two_smul]; abel
  rw [e,norm_smul,Real.norm_ofNat] at g
  linarith
end Probe

#print axioms exchange_nonneg
#print axioms exchange_formula
#print axioms exchange_dist
#print axioms odd_observable
#print axioms odd_young
#print axioms Probe.expect
#print axioms Probe.contraction
#print axioms Probe.reflection
#print axioms Probe.diff_bound
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {ι : Type*}

theorem distance_sum (S : Finset ι) (f : ι → E) :
    (∑ i ∈ S, ∑ j ∈ S, ‖f i-f j‖^2) =
      2*S.card*(∑ i ∈ S, ‖f i‖^2)-2*‖∑ i ∈ S, f i‖^2 := by
  simp only [norm_sub_sq_real,sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,
    ←mul_sum,←sum_inner,←inner_sum,real_inner_self_eq_norm_sq]
  ring

theorem distance_upper (S : Finset ι) (f : ι → E) (c : E) {u : ℝ}
    (h : ∀ i∈S, ‖f i-c‖^2≤u) :
    (∑ i ∈ S, ∑ j ∈ S, ‖f i-f j‖^2) ≤ 2*S.card^2*u := by
  have a := distance_sum S (fun j => f j-c)
  simp only [sub_sub_sub_cancel_right] at a
  rw [a]
  have b := sum_le_sum h
  rw [sum_const,nsmul_eq_mul] at b
  linarith only [mul_le_mul_of_nonneg_left b (Nat.cast_nonneg S.card : 0≤(S.card:ℝ)),
    sq_nonneg ‖∑ i∈S,(f i-c)‖]

omit [InnerProductSpace ℝ E] in
theorem distance_lower (S : Finset ι) (f : ι → E) {a : ℝ}
    (h : ∀ i∈S, ∀ j∈S, i≠j → a≤‖f i-f j‖^2) :
    S.card*(S.card-1:ℝ)*a ≤ ∑ i ∈ S, ∑ j ∈ S, ‖f i-f j‖^2 := by
  classical
  rw [mul_assoc, ←nsmul_eq_mul,←sum_const]
  apply sum_le_sum
  intro i hi
  have c : 0<S.card := card_pos.mpr ⟨i,hi⟩
  have u := sum_le_sum (s:=S.erase i) (f:=fun _ => a) (g:=fun j => ‖f i-f j‖^2)
    (fun j hj => h i hi j (mem_of_mem_erase hj) (Ne.symm (mem_erase.mp hj).1))
  rw [sum_const,nsmul_eq_mul,card_erase_of_mem hi,Nat.cast_sub c,Nat.cast_one] at u
  rw [←add_sum_erase _ _ hi,sub_self,norm_zero,zero_pow (by decide : (2:ℕ)≠0),zero_add]
  exact u

theorem distance_cap (S : Finset ι) (f : ι → E) (c : E) {a u b : ℝ}
    (n : 1<(S.card : ℝ))
    (h : ∀ i∈S, ∀ j∈S, i≠j → a-b≤‖f i-f j‖^2)
    (k : ∀ i∈S, ‖f i-c‖^2≤u) :
    a≤ 2*S.card*u/(S.card-1)+b := by
  have m := (distance_lower S f h).trans (distance_upper S f c k)
  rw [←sub_le_iff_le_add,le_div_iff₀ (by linarith : 0<(S.card:ℝ)-1)]
  apply le_of_mul_le_mul_left _ (by linarith : 0<(S.card:ℝ))
  linarith only [m]

theorem centered_site (p : Probe E) {v : E} (h : ‖v‖=1) {x r : ℝ}
    (low : 0≤x) (high : x≤1) (a : |p.value v-x|≤r) :
    ‖p.P v-x • v‖^2≤x*(1-x)+r := by
  have w : |1-2*x|≤1 := by rw [abs_le]; constructor <;> linarith
  have t := mul_le_mul w a (abs_nonneg _) (by norm_num)
  rw [←abs_mul,one_mul] at t
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm,p.expect,
    norm_smul,h,mul_one,Real.norm_eq_abs,sq_abs,←Probe.value]
  linarith only [(le_abs_self _).trans t]

#print axioms distance_sum
#print axioms distance_upper
#print axioms distance_lower
#print axioms distance_cap
#print axioms centered_site
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {T : ℕ}

structure ArrayTest (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] (T : ℕ) where
  p : ℕ → Probe E
  s : ℕ → (E ≃ₗᵢ[ℝ] E)
  flipL : ∀ i, i<T → ∀ v, (p i).P (s i v)=s i ((p (i+1)).P v)
  flipR : ∀ i, i<T → ∀ v, (p (i+1)).P (s i v)=s i ((p i).P v)
  fixed : ∀ i, i<T → ∀ j, j≠i → j≠i+1 → ∀ v, (p j).P (s i v)=s i ((p j).P v)

theorem observed_mismatch (p q : Probe E) (v : E) (i : E ≃ₗᵢ[ℝ] E)
    (l : p.P (i v)=i (q.P v)) (r : q.P (i v)=i (p.P v)) :
    |p.value v-q.value v| ≤ ‖v-i v‖*‖p.P v-q.P v‖ := by
  have g : ∀ x y, ⟪x,(p.P-q.P) y⟫_ℝ=⟪(p.P-q.P) x,y⟫_ℝ := by
    intro x y
    simp only [LinearMap.sub_apply,inner_sub_left,inner_sub_right,p.symm x y,q.symm x y]
  have a : (p.P-q.P) (i v) = -i ((p.P-q.P) v) := by
    simp only [LinearMap.sub_apply,l,r,map_sub,neg_sub]
  simpa only [LinearMap.sub_apply,inner_sub_right,p.expect,q.expect] using odd_observable v i (p.P-q.P) g a

theorem moved_pair (p q : Probe E) {v w : E} (a : ‖v‖=1) (b : ‖w‖=1) :
    |‖p.P v-q.P v‖^2-‖p.P w-q.P w‖^2|≤2*‖v-w‖ := by
  have u := (p.diff_bound q v).trans a.le
  have t := (p.diff_bound q w).trans b.le
  have k := p.diff_bound q (v-w)
  rw [map_sub,map_sub,sub_sub_sub_comm] at k
  have d := (abs_norm_sub_norm_le (p.P v-q.P v) (p.P w-q.P w)).trans k
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) d (abs_nonneg _) (by norm_num)

noncomputable def prob (X : ArrayTest E T) (v : E) (i : ℕ) := (X.p i).value v
noncomputable def cost (X : ArrayTest E T) (v : E) (i : ℕ) := ‖v-X.s i v‖
noncomputable def pairD (X : ArrayTest E T) (v : E) (i j : ℕ) := ‖(X.p i).P v-(X.p j).P v‖^2
noncomputable def fire (X : ArrayTest E T) (v : E) (i : ℕ) := exchange v (X.s i)

variable (X : ArrayTest E T) {v : E} (hv : ‖v‖=1)

theorem pairD_symm (v : E) (i j : ℕ) : pairD X v i j=pairD X v j i := by
  unfold pairD
  rw [norm_sub_rev]

theorem prob_change (v : E) {i : ℕ} (hi : i<T) :
    |prob X v i-prob X v (i+1)|^2 ≤ 4*fire X v i*pairD X v i (i+1) := by
  have h := observed_mismatch _ _ v (X.s i) (X.flipL i hi v) (X.flipR i hi v)
  have f := pow_le_pow_left₀ (abs_nonneg _) h 2
  rw [mul_pow] at f
  unfold prob fire exchange pairD
  linarith

include hv

theorem prob_bounds (i : ℕ) : 0≤prob X v i ∧ prob X v i≤1 := by
  unfold prob Probe.value
  have c := ((X.p i).contraction v).trans hv.le
  exact ⟨sq_nonneg _,by nlinarith [norm_nonneg ((X.p i).P v)]⟩

theorem prob_lip {i : ℕ} (hi : i<T) :
    |prob X v i-prob X v (i+1)|≤cost X v i := by
  have h := observed_mismatch _ _ v (X.s i) (X.flipL i hi v) (X.flipR i hi v)
  exact h.trans (mul_le_of_le_one_right (norm_nonneg _)
    (((X.p i).diff_bound (X.p (i+1)) v).trans hv.le))

theorem pair_lip {i j : ℕ} (hi : i<T) (a : j≠i) (b : j≠i+1) :
    |pairD X v i j-pairD X v (i+1) j|≤2*cost X v i := by
  have e := moved_pair (X.p i) (X.p j) hv ((X.s i).norm_map v |>.trans hv)
  rw [X.flipL i hi v, X.fixed i hi j a b v,←map_sub,LinearIsometryEquiv.norm_map] at e
  exact e

#print axioms observed_mismatch
#print axioms moved_pair
#print axioms pairD_symm
#print axioms prob_change
#print axioms prob_bounds
#print axioms prob_lip
#print axioms pair_lip
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {T : ℕ}

theorem walk_interval {a b i j : ℕ} {f g : ℕ → ℝ}
    (pos : ∀ r, 0 ≤ g r) (l : a ≤ i) (m : i ≤ j) (r : j ≤ b)
    (step : ∀ k, i ≤ k → k < j → |f k-f (k+1)| ≤ g k) :
    |f i-f j| ≤ ∑ k ∈ Ico a b,g k := by
  rw [abs_sub_comm,←sum_Ico_sub f m]
  have h : Ico i j ⊆ Ico a b := by
    intro x hx
    simp only [mem_Ico] at *
    omega
  refine le_trans (abs_sum_le_sum_abs _ _) (le_trans ?_
    (sum_le_sum_of_subset_of_nonneg h (fun k _ _ => pos k)))
  apply sum_le_sum
  intro k hk
  rw [abs_sub_comm]
  exact step _ (mem_Ico.mp hk).1 (mem_Ico.mp hk).2

noncomputable def travel (X : ArrayTest E T) (v : E) (a b : ℕ) :=
    ∑ k ∈ Ico a b,cost X v k

theorem travel_nonneg (X : ArrayTest E T) (v : E) (a b : ℕ) :
    0 ≤ travel X v a b := sum_nonneg (fun _ _ => norm_nonneg _)

variable (X : ArrayTest E T) {v : E} (hv : ‖v‖=1)

include hv
theorem local_value {a b i j : ℕ} (bt : b ≤ T) (ai : i∈Icc a b) (aj : j∈Icc a b) :
    |prob X v i-prob X v j| ≤ travel X v a b := by
  rw [mem_Icc] at ai aj
  rcases le_total i j with h|h
  · exact walk_interval (f:=prob X v) (g:=cost X v) (fun _ => norm_nonneg _)
      ai.1 h aj.2 (fun k _ hk => prob_lip X hv (by omega))
  · rw [abs_sub_comm]
    exact walk_interval (f:=prob X v) (g:=cost X v) (fun _ => norm_nonneg _)
      aj.1 h ai.2 (fun k _ hk => prob_lip X hv (by omega))

theorem local_two {a b i j : ℕ} (bt : b ≤ T) (ai : a ≤ i) (m : i < j) (jb : j ≤ b) :
    |pairD X v a b-pairD X v i j| ≤ 4*travel X v a b := by
  let g := fun k => 2*cost X v k
  have e : (∑ k ∈ Ico a b,g k)=2*travel X v a b :=
    (mul_sum (Ico a b) (cost X v) 2).symm
  have hg : ∀ k, 0 ≤ g k := fun k => mul_nonneg (by norm_num) (norm_nonneg _)
  have z := walk_interval (f:=fun k => pairD X v k b) hg (a:=a) (b:=b) le_rfl ai
    (show i ≤ b by omega) (fun k _ hk => pair_lip X hv (by omega) (by omega) (by omega))
  have u := walk_interval (f:=fun k => pairD X v k i) hg (a:=a) (b:=b) (by omega : a ≤ j)
    jb le_rfl (fun k hk h => pair_lip X hv (by omega) (by omega) (by omega))
  rw [e] at z u
  rw [pairD_symm X v j i,pairD_symm X v b i] at u
  rw [abs_le] at z u ⊢
  constructor <;> linarith

theorem local_pairs {a b i j : ℕ} (bt : b ≤ T) (ai : i∈Icc a b) (aj : j∈Icc a b)
    (ne : i≠j) :
    |pairD X v a b-pairD X v i j| ≤ 4*travel X v a b := by
  rw [mem_Icc] at ai aj
  rcases lt_or_gt_of_ne ne with h|h
  · exact local_two X hv bt ai.1 h aj.2
  · rw [pairD_symm X v i j]
    exact local_two X hv bt aj.1 h ai.2

#print axioms walk_interval
#print axioms travel_nonneg
#print axioms local_value
#print axioms local_two
#print axioms local_pairs
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {T : ℕ}

variable (X : ArrayTest E T) {v : E} (hv : ‖v‖=1)

noncomputable def bulk (X : ArrayTest E T) (v : E) : ℝ :=
    ∑ i∈range T, fire X v i

theorem bulk_nonneg (v : E) : 0 ≤ bulk X v :=
    sum_nonneg (fun _ _ => exchange_nonneg _ _)

theorem travel_bound (v : E) {a b : ℕ} (bt : b ≤ T) :
    travel X v a b ≤ 2*Real.sqrt ((↑(b-a) : ℝ)*bulk X v) := by
  have c := sum_mul_sq_le_sq_mul_sq (Ico a b) (fun _ => (1:ℝ)) (cost X v)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,Nat.card_Ico] at c
  have h : Ico a b ⊆ range T := fun i hi => mem_range.mpr (lt_of_lt_of_le (mem_Ico.mp hi).2 bt)
  have b0 := bulk_nonneg X v
  have k : (∑ i∈Ico a b,cost X v i^2) ≤ 4*bulk X v := by
    unfold bulk
    rw [mul_sum]
    refine le_trans (sum_le_sum ?_) (sum_le_sum_of_subset_of_nonneg h
      (fun i _ _ => mul_nonneg (by norm_num) (exchange_nonneg _ _)))
    intro i _
    unfold cost fire exchange
    linarith
  apply (sq_le_sq₀ (travel_nonneg _ _ _ _) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by positivity)]
  exact c.trans ((mul_le_mul_of_nonneg_left k (Nat.cast_nonneg (b-a) : 0 ≤ (↑(b-a) : ℝ))).trans
    (by apply le_of_eq; ring))

theorem window_arith {D x w r : ℝ} (hr : 0 ≤ r) (hw : 1 ≤ w)
    (bound : D ≤ 2*(w+1)*(x*(1-x)+r)/(w+1-1)+8*r) :
    D ≤ 2*(x*(1-x)+1/(4*w)+6*r) := by
  rw [add_sub_cancel_right] at bound
  have wp : 0<w := by linarith
  rw [←sub_le_iff_le_add,le_div_iff₀ wp] at bound
  field_simp
  nlinarith only [bound,sq_nonneg (2*x-1),mul_le_mul_of_nonneg_right hw hr]

noncomputable def cushion (w : ℕ) (e : ℝ) := 1/(4*w)+12*Real.sqrt (w*e)

theorem cushion_pos {w : ℕ} (pw : 0<w) (e : ℝ) : 0<cushion w e := by
  unfold cushion
  positivity

include hv

theorem window_pair {a b i j k : ℕ} (bt : b ≤ T) (ab : a<b)
    (mi : i∈Icc a b) (mj : j∈Icc a b) (mk : k∈Icc a b) (ne : i≠j) :
    pairD X v i j ≤ 2*(prob X v k*(1-prob X v k)+cushion (b-a) (bulk X v)) := by
  let c := travel X v a b
  let x := prob X v k
  let f : ℕ → E := fun l => (X.p l).P v
  have z : 1 ≤ (↑(b-a) : ℝ) := by exact_mod_cast (show 1 ≤ b-a by omega)
  have cardEq : ((Icc a b).card:ℝ)=(↑(b-a) : ℝ)+1 := by
    rw [Nat.card_Icc,show b+1-a=b-a+1 by omega,Nat.cast_add,Nat.cast_one]
  have upper : ∀ l∈Icc a b, ‖f l-x • v‖^2 ≤ x*(1-x)+c := by
    intro l ml
    have e := prob_bounds X hv k
    exact centered_site (X.p l) hv e.1 e.2 (local_value X hv bt ml mk)
  have lo : ∀ r∈Icc a b, ∀ s∈Icc a b, r≠s →
      pairD X v i j-8*c ≤ ‖f r-f s‖^2 := by
    intro r mr s ms rs
    have g := abs_le.mp (local_pairs X hv bt mi mj ne)
    have h := abs_le.mp (local_pairs X hv bt mr ms rs)
    change pairD X v i j-8*travel X v a b ≤ pairD X v r s
    linarith
  have d := distance_cap _ _ _ (by rw [cardEq]; linarith) lo upper
  rw [cardEq] at d
  have p := window_arith (travel_nonneg X v a b) z d
  unfold cushion
  unfold x at p
  linarith only [p,travel_bound X v (a:=a) bt]

omit hv in
theorem containing_window {w i : ℕ} (pw : 0<w) (wt : w ≤ T) (it : i<T) :
    ∃ a b, b ≤ T ∧ a<b ∧ i∈Icc a b ∧ i+1∈Icc a b ∧ b-a=w := by
  refine ⟨min i (T-w),min i (T-w)+w,?_⟩
  simp only [mem_Icc]
  omega

#print axioms bulk_nonneg
#print axioms travel_bound
#print axioms window_arith
#print axioms cushion_pos
#print axioms window_pair
#print axioms containing_window
end ScoreOrbit

namespace ScoreOrbit
open Finset

noncomputable def shade (δ x : ℝ) := (2*x-1)/Real.sqrt (1+4*δ)
noncomputable def phase (δ x : ℝ) := Real.arcsin (shade δ x)/2
noncomputable def speed (δ x : ℝ) :=
  (1/Real.sqrt (1-(shade δ x)^2)*(2/Real.sqrt (1+4*δ)))/2

variable {δ x y : ℝ}

theorem shade_interior (p : 0<δ) (a : 0 ≤ x) (b : x ≤ 1) :
    -1 < shade δ x ∧ shade δ x < 1 := by
  have h : 1 < Real.sqrt (1+4*δ) := by
    have g := Real.sqrt_lt_sqrt (by norm_num : (0:ℝ) ≤ 1) (by linarith : (1:ℝ) < 1+4*δ)
    rwa [Real.sqrt_one] at g
  have e : 0 < Real.sqrt (1+4*δ) := by positivity
  unfold shade
  rw [lt_div_iff₀ e,div_lt_iff₀ e]
  constructor <;> linarith

theorem phase_deriv (p : 0<δ) (a : 0 ≤ x) (b : x ≤ 1) :
    HasDerivAt (phase δ) (speed δ x) x := by
  obtain ⟨l,r⟩ := shade_interior p a b
  have e : HasDerivAt (shade δ) (2/Real.sqrt (1+4*δ)) x := by
    have t := ((((hasDerivAt_id' x).const_mul (2:ℝ)).sub_const 1).div_const (Real.sqrt (1+4*δ)))
    rw [mul_one] at t
    exact t
  exact ((Real.hasDerivAt_arcsin l.ne' r.ne).comp x e).div_const 2

theorem speed_exact (p : 0<δ) (a : 0 ≤ x) (b : x ≤ 1) :
    (speed δ x)^2*(4*(x*(1-x)+δ))=1 := by
  obtain ⟨l,r⟩ := shade_interior p a b
  have t : 0<1-shade δ x^2 := by nlinarith
  have e : 0<1+4*δ := by positivity
  unfold speed
  rw [div_pow,mul_pow,div_pow,div_pow,Real.sq_sqrt t.le,Real.sq_sqrt e.le]
  field_simp
  unfold shade
  rw [div_pow,Real.sq_sqrt e.le]
  field_simp
  ring

theorem phase_cont (δ : ℝ) : Continuous (phase δ) := by
  unfold phase shade
  exact (Real.continuous_arcsin.comp (by fun_prop)).div_const _

theorem step_forward {e D : ℝ} (p : 0<δ) (a : 0 ≤ x) (b : y ≤ 1) (c : x<y)
    (E0 : 0 ≤ e) (B : (y-x)^2 ≤ 4*e*D)
    (l : D ≤ 2*(x*(1-x)+δ)) (r : D ≤ 2*(y*(1-y)+δ)) :
    (phase δ y-phase δ x)^2 ≤ 2*e := by
  obtain ⟨u,m,h⟩ := exists_hasDerivAt_eq_slope (phase δ) (speed δ) c
    (phase_cont δ).continuousOn (fun z hz => phase_deriv p (a.trans hz.1.le) (hz.2.le.trans b))
  have k := speed_exact p (a.trans m.1.le) (m.2.le.trans b)
  have d : D ≤ 2*(u*(1-u)+δ) := by
    by_cases s : u+x ≤ 1
    · nlinarith only [l,mul_nonneg (sub_nonneg.mpr m.1.le) (sub_nonneg.mpr s)]
    · have z : 1 ≤ u+y := by linarith
      nlinarith only [r,mul_nonneg (sub_nonneg.mpr m.2.le) (sub_nonneg.mpr z)]
  rw [eq_div_iff (sub_pos.mpr c).ne'] at h
  rw [←h,mul_pow]
  calc
    _ ≤ speed δ u^2*(4*e*(2*(u*(1-u)+δ))) := by
      exact mul_le_mul_of_nonneg_left (B.trans
        (mul_le_mul_of_nonneg_left d (by positivity))) (sq_nonneg _)
    _ = 2*e := by linear_combination 2*e*k

theorem step_squared {e D : ℝ} (p : 0<δ) (a : 0 ≤ x ∧ x ≤ 1) (b : 0 ≤ y ∧ y ≤ 1)
    (E0 : 0 ≤ e) (B : |x-y|^2 ≤ 4*e*D)
    (l : D ≤ 2*(x*(1-x)+δ)) (r : D ≤ 2*(y*(1-y)+δ)) :
    (phase δ y-phase δ x)^2 ≤ 2*e := by
  rw [sq_abs] at B
  rcases lt_trichotomy x y with h|h|h
  · rw [←neg_sub y x,neg_sq] at B
    exact step_forward p a.1 b.2 h E0 B l r
  · rw [h,sub_self,zero_pow (by decide : (2:ℕ)≠0)]
    positivity
  · rw [←neg_sub (phase δ x) (phase δ y),neg_sq]
    exact step_forward p b.1 a.2 h E0 B r l

#print axioms shade_interior
#print axioms phase_deriv
#print axioms speed_exact
#print axioms phase_cont
#print axioms step_forward
#print axioms step_squared
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {T : ℕ}

variable (X : ArrayTest E T) {v : E} (hv : ‖v‖=1)

theorem regular_arc (v : E) (h : ‖v‖=1) {w : ℕ}
    (p : 0<w) (b : w ≤ T) :
    let δ := cushion w (bulk X v)
    (phase δ (prob X v T)-phase δ (prob X v 0))^2 ≤ 2*T*bulk X v := by
  let δ := cushion w (bulk X v)
  let F := fun j => phase δ (prob X v j)
  have s : ∀ i∈range T,(F (i+1)-F i)^2 ≤ 2*fire X v i := by
    intro i hi
    have t := mem_range.mp hi
    obtain ⟨a,d,ds,lt,il,ir,c⟩ := containing_window p b t
    have l := window_pair X h ds lt il ir il (by omega)
    have r := window_pair X h ds lt il ir ir (by omega)
    rw [c] at l r
    exact step_squared (cushion_pos p _) (prob_bounds X h i) (prob_bounds X h (i+1))
      (exchange_nonneg _ _) (prob_change X v t) l r
  have k := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ))
    (fun i => F (i+1)-F i)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range,sum_range_sub] at k
  have u := sum_le_sum s
  rw [←mul_sum] at u
  exact k.trans ((mul_le_mul_of_nonneg_left u (Nat.cast_nonneg T : (0:ℝ) ≤ ↑T)).trans
    (by unfold bulk; apply le_of_eq; ring))

theorem phase_limit_value {θ : ℝ} (p : 0 ≤ θ) (b : θ ≤ Real.pi / 2) :
    phase 0 (Real.cos θ ^ 2)-phase 0 1= -θ := by
  have e : 2*Real.cos θ^2-1=Real.sin (Real.pi/2-2*θ) := by
    rw [Real.sin_pi_div_two_sub,Real.cos_two_mul]
  have h : -(Real.pi/2) ≤ Real.pi/2-2*θ := by linarith
  have k : Real.pi/2-2*θ ≤ Real.pi/2 := by linarith
  unfold phase shade
  norm_num only [mul_zero,add_zero,Real.sqrt_one,div_one,one_pow,mul_one]
  rw [e,Real.arcsin_sin h k,Real.arcsin_one]
  ring

open Filter Topology

theorem phase_limit {g q : ℕ → ℝ} {δ x : ℝ} (p : 0 ≤ δ)
    (a : Tendsto g atTop (𝓝 δ)) (b : Tendsto q atTop (𝓝 x)) :
    Tendsto (fun n => phase (g n) (q n)) atTop (𝓝 (phase δ x)) := by
  have d := ((a.const_mul 4).const_add 1).sqrt
  have c := ((b.const_mul 2).sub_const 1).div d
    (show Real.sqrt (1+4*δ)≠0 by positivity)
  exact (Real.continuous_arcsin.continuousAt.tendsto.comp c).div_const 2

theorem cushion_limit (w : ℕ) {b : ℕ → ℝ} (p : Tendsto b atTop (𝓝 0)) :
    Tendsto (fun n => cushion w (b n)) atTop (𝓝 (1/(4*w))) := by
  have e := (((p.const_mul (w:ℝ)).sqrt).const_mul 12).const_add (1/(4*(w:ℝ)))
  simp only [mul_zero,Real.sqrt_zero,add_zero] at e
  exact e

theorem shrink_limit : Tendsto (fun n : ℕ => 1/(4*(n:ℝ))) atTop (𝓝 0) := by
  have h := tendsto_const_nhds (x:=(1/4:ℝ)) (f:=atTop (α:=ℕ))
  have u := h.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))
  convert u using 1
  ext n
  ring

#print axioms regular_arc
#print axioms phase_limit_value
#print axioms phase_limit
#print axioms cushion_limit
#print axioms shrink_limit
end ScoreOrbit

namespace ScoreOrbit
open Finset

open Filter Topology

theorem angular_lower {b p q : ℕ → ℝ} {θ r : ℝ}
    (hp : 0 ≤ θ) (ht : θ ≤ Real.pi/2)
    (b0 : Tendsto b atTop (𝓝 0)) (p0 : Tendsto p atTop (𝓝 1))
    (q0 : Tendsto q atTop (𝓝 (Real.cos θ^2)))
    (est : ∀ T w, 0<w → w ≤ T →
      let δ := cushion w (b T)
      (phase δ (q T)-phase δ (p T))^2 ≤ 2*T*b T)
    (small : r<θ^2/2) :
    ∀ᶠ T : ℕ in atTop, r<(T:ℝ)*b T := by
  have P : Tendsto (fun _ : ℕ => (1:ℝ)) atTop (𝓝 1) := tendsto_const_nhds
  have Q : Tendsto (fun _ : ℕ => Real.cos θ^2) atTop (𝓝 (Real.cos θ^2)) := tendsto_const_nhds
  have d := ((phase_limit le_rfl shrink_limit Q).sub (phase_limit le_rfl shrink_limit P)).pow 2
  rw [phase_limit_value hp ht,neg_sq] at d
  have w0 : ∀ᶠ w : ℕ in atTop, 0<w := eventually_gt_atTop 0
  obtain ⟨w,g,wP⟩ := (w0.and (d.eventually (lt_mem_nhds
    (show 2*r<θ^2 by linarith)))).exists
  have pδ : 0 ≤ 1/(4*(w:ℝ)) := by positivity
  have a := ((phase_limit pδ (cushion_limit w b0) q0).sub
    (phase_limit pδ (cushion_limit w b0) p0)).pow 2
  filter_upwards [eventually_ge_atTop w,a.eventually (lt_mem_nhds wP)] with T wt u
  have h := lt_of_lt_of_le u (est T w g wt)
  linarith


open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pin_complement (B : Probe E) {v : E} (h : ‖v‖=1) :
    ‖v-B.P v‖^2=1-B.value v := by
  rw [norm_sub_sq_real,h,B.expect,Probe.value]
  ring

theorem compressed_value (B P : Probe E) {c : ℝ}
    (h : ∀ w, B.P (P.P (B.P w))=c • B.P w) (v : E) :
    P.value (B.P v)=c*B.value v := by
  rw [←P.expect,←B.symm v,h v,real_inner_smul_right,B.expect]

theorem pin_close (B P : Probe E) {v : E} (hv : ‖v‖=1) {c : ℝ}
    (h : ∀ w, B.P (P.P (B.P w))=c • B.P w) :
    |P.value v-c*B.value v| ≤ 2*Real.sqrt (1-B.value v) := by
  rw [←compressed_value B P h v,←pin_complement B hv,Real.sqrt_sq (norm_nonneg _)]
  have a := (P.contraction v).trans hv.le
  have b := (P.contraction (B.P v)).trans ((B.contraction v).trans hv.le)
  have d := P.contraction (v-B.P v)
  rw [map_sub] at d
  have f := (abs_norm_sub_norm_le (P.P v) (P.P (B.P v))).trans d
  rw [Probe.value,Probe.value,sq_sub_sq,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (by linarith) f (abs_nonneg _) (by norm_num)

theorem prob_nonnegative (B : Probe E) {v : E} (h : ‖v‖=1) :
    0 ≤ 1-B.value v := by
  rw [←pin_complement B h]
  exact sq_nonneg _

#print axioms angular_lower
#print axioms pin_complement
#print axioms compressed_value
#print axioms pin_close
#print axioms prob_nonnegative
end ScoreOrbit

namespace ScoreOrbit
open Finset

open Filter Topology

variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
variable (X : ∀ n : ℕ, ArrayTest (H n) n) (B : ∀ n : ℕ, Probe (H n)) (v : ∀ n : ℕ, H n)
variable (hv : ∀ n, ‖v n‖=1)

noncomputable def action (n : ℕ) :=
   bulk (X n) (v n)+(1-prob (X n) (v n) 0)+(1-(B n).value (v n))

include hv

theorem cost_split (n : ℕ) :
    0 ≤ bulk (X n) (v n) ∧ bulk (X n) (v n) ≤ action X B v n ∧
    0 ≤ 1-prob (X n) (v n) 0 ∧ 1-prob (X n) (v n) 0 ≤ action X B v n ∧
    0 ≤ 1-(B n).value (v n) ∧ 1-(B n).value (v n) ≤ action X B v n := by
  have a := bulk_nonneg (X n) (v n)
  have b : 0 ≤ 1-prob (X n) (v n) 0 := prob_nonnegative _ (hv n)
  have c := prob_nonnegative (B n) (hv n)
  unfold action
  exact ⟨a,by linarith,b,by linarith,c,by linarith⟩

theorem pinned_lower {θ r : ℝ} (hp : 0 ≤ θ) (ht : θ ≤ Real.pi/2)
    (pin : ∀ n w, (B n).P (((X n).p n).P ((B n).P w))=Real.cos θ^2 • (B n).P w)
    (cheap : Tendsto (action X B v) atTop (𝓝 0)) (small : r<θ^2/2) :
    ∀ᶠ n : ℕ in atTop, r<(n:ℝ)*action X B v n := by
  have s := cost_split X B v hv
  have b0 : Tendsto (fun n => bulk (X n) (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (s n).1) (fun n => (s n).2.1) cheap
  have p0 : Tendsto (fun n => prob (X n) (v n) 0) atTop (𝓝 1) := by
    have a : Tendsto (fun n => 1-prob (X n) (v n) 0) atTop (𝓝 0) :=
      squeeze_zero (fun n => (s n).2.2.1) (fun n => (s n).2.2.2.1) cheap
    simpa only [sub_sub_cancel,sub_zero] using a.const_sub 1
  have q : Tendsto (fun n => 1-(B n).value (v n)) atTop (𝓝 0) :=
    squeeze_zero (fun n => (s n).2.2.2.2.1) (fun n => (s n).2.2.2.2.2) cheap
  have x := q.sqrt.const_mul 2
  rw [Real.sqrt_zero,mul_zero] at x
  have t : Tendsto (fun n => |prob (X n) (v n) n-Real.cos θ^2*(B n).value (v n)|)
      atTop (𝓝 0) := squeeze_zero (fun _ => abs_nonneg _) (fun n =>
        pin_close (B n) ((X n).p n) (hv n) (pin n)) x
  have q0 : Tendsto (fun n => prob (X n) (v n) n) atTop (𝓝 (Real.cos θ^2)) := by
    have t' := t.neg
    rw [neg_zero] at t'
    have u : Tendsto (fun n => prob (X n) (v n) n-Real.cos θ^2*(B n).value (v n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le t' t (fun _ => neg_abs_le _) (fun _ => le_abs_self _)
    have y := u.add ((q.const_sub 1).const_mul (Real.cos θ^2))
    simpa only [sub_sub_cancel,sub_zero,mul_one,zero_add,sub_add_cancel] using y
  have g := angular_lower hp ht b0 p0 q0
    (fun n _ p h => regular_arc (X n) (v n) (hv n) p h) small
  filter_upwards [g] with n h
  exact h.trans_le (mul_le_mul_of_nonneg_left (s n).2.1 (Nat.cast_nonneg _))

#print axioms cost_split
#print axioms pinned_lower
end ScoreOrbit

namespace ScoreOrbit
open Finset

open Filter Topology

theorem trial_bound {n θ u : ℝ} (ph : 0<n)
    (trial : u ≤ n*Real.sin (θ/n)^2/2) : n*u ≤ θ^2/2 := by
  have t : Real.sin (θ/n)^2 ≤ (θ/n)^2 := Real.sin_sq_le_sq
  have h : u ≤ n*(θ/n)^2/2 := trial.trans (by gcongr)
  have s : n*(n*(θ/n)^2/2)=θ^2/2 := by field_simp
  exact (mul_le_mul_of_nonneg_left h ph.le).trans s.le

theorem add_two_limit {g : ℕ → ℝ} {e : ℝ}
    (h : Tendsto (fun n : ℕ => (n:ℝ)*g n) atTop (𝓝 e)) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(g n/(n+2))) atTop (𝓝 e) := by
  have c := tendsto_const_nhds (x:=(2:ℝ)) (f:=atTop (α:=ℕ))
  have t := (c.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ))).const_add 1
  have u := h.div t (by norm_num)
  rw [add_zero,div_one] at u
  apply u.congr'
  filter_upwards [eventually_gt_atTop 0] with n hn
  have p : 0 < (n:ℝ) := by exact_mod_cast hn
  dsimp
  field_simp


variable {H : ℕ → Type*} [∀ n, NormedAddCommGroup (H n)] [∀ n, InnerProductSpace ℝ (H n)]
variable (X : ∀ n : ℕ, ArrayTest (H n) n) (B : ∀ n : ℕ, Probe (H n)) (v : ∀ n : ℕ, H n)
variable (hv : ∀ n, ‖v n‖=1)

include hv
theorem sharp_chain {θ : ℝ} (hp : 0 ≤ θ) (ht : θ ≤ Real.pi/2)
    (pin : ∀ n w, (B n).P (((X n).p n).P ((B n).P w))=Real.cos θ^2 • (B n).P w)
    (trial : ∀ n : ℕ, 0<n → action X B v n ≤ n*Real.sin (θ/n)^2/2) :
    Tendsto (fun n : ℕ => (n:ℝ)*action X B v n) atTop (𝓝 (θ^2/2)) := by
  have z : ∀ n : ℕ, 0<n → (n:ℝ)*action X B v n ≤ θ^2/2 := by
    intro n hn
    exact trial_bound (by exact_mod_cast hn) (trial n hn)
  have a : ∀ᶠ n : ℕ in atTop, action X B v n ≤ (θ^2/2)/(n:ℝ) := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [le_div_iff₀ (by exact_mod_cast hn : 0<(n:ℝ)),mul_comm]
    exact z n hn
  have c := tendsto_const_nhds (x:=θ^2/2) (f:=atTop (α:=ℕ))
  have cheap : Tendsto (action X B v) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall ?_) a
      (c.div_atTop (tendsto_natCast_atTop_atTop (R:=ℝ)))
    intro n
    have s := cost_split X B v hv n
    exact s.1.trans s.2.1
  apply tendsto_order.mpr
  constructor
  · exact fun _ => pinned_lower X B v hv hp ht pin cheap
  · intro b bs
    filter_upwards [eventually_gt_atTop 0] with n hn
    exact lt_of_le_of_lt (z n hn) bs

theorem printed_chain (pin : ∀ n w, (B n).P (((X n).p n).P ((B n).P w))=(1/64:ℝ) • (B n).P w)
    (trial : ∀ n : ℕ, 0<n → action X B v n ≤ n*Real.sin (Real.arccos (1/8)/n)^2/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(action X B v n/(n+2))) atTop
      (𝓝 (Real.arccos (1/8)^2/2)) := by
  apply add_two_limit
  apply sharp_chain X B v hv (Real.arccos_nonneg _) (Real.arccos_le_pi_div_two.mpr (by norm_num)) _ trial
  intro n w
  rw [pin,Real.cos_arccos (by norm_num) (by norm_num)]
  norm_num

#print axioms trial_bound
#print axioms add_two_limit
#print axioms sharp_chain
#print axioms printed_chain
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
open Function
variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

abbrev Grid (I α : Type*) [Fintype I] [DecidableEq I] [Fintype α] :=
    EuclideanSpace ℝ (I → α)

theorem inner_sum_real {δ : Type*} [Fintype δ] (u v : EuclideanSpace ℝ δ) :
    ⟪u,v⟫_ℝ=∑ i,u i*v i := by
  rw [PiLp.inner_apply]
  simp [mul_comm]

noncomputable def leg (i : I) (a b : α → ℝ) : Grid I α →ₗ[ℝ] Grid I α where
  toFun v := WithLp.toLp 2 (fun x => a (x i)*∑ r,b r*v (update x i r))
  map_add' v w := by
    apply PiLp.ext
    intro x
    simp only [PiLp.add_apply,mul_add,sum_add_distrib]
  map_smul' c v := by
    apply PiLp.ext
    intro x
    simp only [PiLp.smul_apply,RingHom.id_apply,smul_eq_mul]
    rw [mul_left_comm (c:ℝ)]
    congr 1
    rw [mul_sum]
    apply sum_congr rfl
    intro r _
    ring

theorem leg_at (i : I) (a b : α → ℝ) (v : Grid I α) (x : I → α) :
    (leg i a b v) x=a (x i)*∑ r,b r*v (update x i r) := rfl

omit [Fintype α] in
noncomputable def changeSlot (i : I) : ((I → α) × α) ≃ ((I → α) × α) where
  toFun p := (update p.1 i p.2,p.1 i)
  invFun p := (update p.1 i p.2,p.1 i)
  left_inv x := by simp
  right_inv x := by simp

theorem leg_symm (i : I) (a b : α → ℝ) (v w : Grid I α) :
    ⟪v,leg i a b w⟫_ℝ=⟪leg i b a v,w⟫_ℝ := by
  let f : ((I → α) × α) → ℝ := fun p =>
    v p.1 * (a (p.1 i)*(b p.2*w (update p.1 i p.2)))
  have h := (changeSlot (α:=α) i).sum_comp f
  rw [inner_sum_real,inner_sum_real]
  simp only [Fintype.sum_prod_type,f,changeSlot,Equiv.coe_fn_mk,update_self,update_idem,
    update_eq_self] at h
  simp only [leg_at,mul_sum,sum_mul]
  rw [←h]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  ring

noncomputable def pairing (a b : α → ℝ) := ∑ t,a t*b t

theorem leg_pair (i : I) (a b c d : α → ℝ) (v : Grid I α) :
    leg i a b (leg i c d v)=(pairing b c) • leg i a d v := by
  apply PiLp.ext
  intro x
  simp only [leg_at,PiLp.smul_apply,smul_eq_mul,pairing,update_self,update_idem,
    ←mul_assoc,←sum_mul]
  ring

noncomputable def testAt (i : I) (a : α → ℝ) (h : pairing a a=1) : Probe (Grid I α) where
  P := leg i a a
  symm := leg_symm i a a
  proj v := by rw [leg_pair,h,one_smul]

theorem pairing_symm (a b : α → ℝ) : pairing a b=pairing b a :=
  sum_congr rfl (fun _ _ => mul_comm _ _)

theorem slot_pin (i : I) {a b : α → ℝ} (ha : pairing a a=1) (hb : pairing b b=1)
    (v : Grid I α) :
    (testAt i b hb).P ((testAt i a ha).P ((testAt i b hb).P v)) =
    (pairing a b)^2 • (testAt i b hb).P v := by
  change leg i b b (leg i a a (leg i b b v))=pairing a b^2 • leg i b b v
  rw [leg_pair,leg_pair,smul_smul,pairing_symm b a,sq]

#print axioms inner_sum_real
#print axioms leg_at
#print axioms leg_symm
#print axioms leg_pair
#print axioms pairing_symm
#print axioms slot_pin
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
open Function
variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

def configEquiv (α : Type*) (e : I ≃ I) : (I → α) ≃ (I → α) where
  toFun f := f ∘ e
  invFun f := f ∘ e.symm
  left_inv f := by funext i; simp
  right_inv f := by funext i; simp

noncomputable def reindexSpin (α : Type*) [Fintype α] (e : I ≃ I) :
    Grid I α ≃ₗᵢ[ℝ] Grid I α where
  toFun v := WithLp.toLp 2 (fun x => v (x ∘ e))
  invFun v := WithLp.toLp 2 (fun x => v (x ∘ e.symm))
  left_inv v := by
    apply PiLp.ext
    intro x
    change v ((x ∘ e.symm) ∘ e)=v x
    apply congrArg v.ofLp
    funext i
    simp
  right_inv v := by
    apply PiLp.ext
    intro x
    change v ((x ∘ e) ∘ e.symm)=v x
    apply congrArg v.ofLp
    funext i
    simp
  map_add' v w := rfl
  map_smul' c v := rfl
  norm_map' v := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [←real_inner_self_eq_norm_sq,←real_inner_self_eq_norm_sq,inner_sum_real,inner_sum_real]
    exact (configEquiv α e).sum_comp (fun x => v x*v x)

theorem reindex_at (e : I ≃ I) (v : Grid I α) (x : I → α) :
    (reindexSpin α e v) x=v (x ∘ e) := rfl

theorem moving_leg (e : I ≃ I) (a b : α → ℝ) {i j : I} (t : e j=i) (v : Grid I α) :
    leg i a b (reindexSpin α e v)=reindexSpin α e (leg j a b v) := by
  subst i
  apply PiLp.ext
  intro x
  simp only [leg_at,reindex_at,comp_apply,update_comp_eq_of_injective x e.injective]

noncomputable def noTest (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Probe E where
  P := 0
  symm a b := by simp
  proj a := by simp

abbrev Strand (n : ℕ) (α : Type*) [Fintype α] := Grid (Fin (n+1)) α

def posn (n i : ℕ) : Fin (n+1) := ⟨min i n,by omega⟩
theorem posn_ne {n i j : ℕ} (hi : i ≤ n) (hj : j ≤ n) (h : i≠j) :
    posn n i≠posn n j := by
  simp only [posn,min_eq_left hi,min_eq_left hj,ne_eq,Fin.mk.injEq]
  exact h

noncomputable def pathTests (n : ℕ) (a : α → ℝ) (h : pairing a a=1) :
    ArrayTest (Strand n α) n where
  p j := if j ≤ n then testAt (posn n j) a h else noTest _
  s j := reindexSpin α (Equiv.swap (posn n j) (posn n (j+1)))
  flipL i hi v := by
    rw [ite_eq_left hi.le,ite_eq_left (by omega : i+1 ≤ n)]
    exact moving_leg _ _ _ (Equiv.swap_apply_right _ _) _
  flipR i hi v := by
    rw [ite_eq_left hi.le,ite_eq_left (by omega : i+1 ≤ n)]
    exact moving_leg _ _ _ (Equiv.swap_apply_left _ _) _
  fixed i hi j a₁ a₂ v := by
    by_cases hj : j ≤ n
    · rw [ite_eq_left hj]
      have e : Equiv.swap (posn n i) (posn n (i+1)) (posn n j)=posn n j :=
        Equiv.swap_apply_of_ne_of_ne (posn_ne hj hi.le a₁) (posn_ne hj (by omega) a₂)
      exact moving_leg _ _ _ e _
    · rw [ite_eq_right hj]
      simp [noTest]

theorem path_probe (n i : ℕ) (a : α → ℝ) (h : pairing a a=1) (p : i ≤ n) :
    (pathTests n a h).p i=testAt (posn n i) a h := by
  simp [pathTests,p]

#print axioms reindex_at
#print axioms moving_leg
#print axioms posn_ne
#print axioms path_probe
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
open Function
variable {α I : Type*} [Fintype α] [Fintype I] [DecidableEq I]

noncomputable def productSpin (f : I → α → ℝ) : Grid I α :=
  WithLp.toLp 2 (fun x => ∏ i,f i (x i))

theorem product_at (f : I → α → ℝ) (x : I → α) :
    productSpin f x=∏ i,f i (x i) := rfl

theorem product_inner (f g : I → α → ℝ) :
    ⟪productSpin f,productSpin g⟫_ℝ=∏ i,pairing (f i) (g i) := by
  rw [inner_sum_real]
  simp only [product_at,←prod_mul_distrib,pairing]
  exact (Fintype.prod_sum (κ:=fun _ : I => α) (fun i t => f i t*g i t)).symm

theorem product_unit {f : I → α → ℝ} (h : ∀ i,pairing (f i) (f i)=1) :
    ‖productSpin f‖=1 := by
  apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
  rw [←real_inner_self_eq_norm_sq,product_inner,one_pow]
  exact prod_eq_one (fun i _ => h i)

theorem product_fixed {f : I → α → ℝ} {i : I} {a : α → ℝ} (h : pairing a a=1)
    (eq : f i=a) : (testAt i a h).P (productSpin f)=productSpin f := by
  apply PiLp.ext
  intro x
  change leg i a a _ x=productSpin f x
  rw [leg_at]
  let w := ∏ j∈univ.erase i,f j (x j)
  have d : ∀ r, productSpin f (update x i r)=a r*w := by
    intro r
    rw [product_at,←mul_prod_erase _ _ (mem_univ i),update_self,eq]
    congr 1
    exact prod_congr rfl (fun j hj => by rw [update_of_ne (mem_erase.mp hj).1])
  simp only [d,←mul_assoc,←sum_mul]
  unfold pairing at h
  rw [h,mul_one,product_at,←mul_prod_erase _ _ (mem_univ i),eq]

theorem product_swap (f : I → α → ℝ) (i j : I) :
    reindexSpin α (Equiv.swap i j) (productSpin f)=
      productSpin (fun k => f (Equiv.swap i j k)) := by
  apply PiLp.ext
  intro x
  rw [reindex_at,product_at,product_at]
  have h := Equiv.prod_comp (Equiv.swap i j) (fun k => f k ((x ∘ Equiv.swap i j) k))
  simpa only [comp_apply,Equiv.swap_apply_self] using h.symm

theorem product_cost {f : I → α → ℝ} (h : ∀ i,pairing (f i) (f i)=1)
    {i j : I} (dif : i≠j) :
    exchange (productSpin f) (reindexSpin α (Equiv.swap i j)) =
      (1-pairing (f i) (f j)^2)/2 := by
  rw [exchange_formula,product_unit h,product_swap,product_inner,one_pow]
  rw [←mul_prod_erase _ _ (mem_univ i),←mul_prod_erase _ _ (mem_erase.mpr ⟨dif.symm,mem_univ j⟩)]
  rw [Equiv.swap_apply_left,Equiv.swap_apply_right,pairing_symm (f j) (f i)]
  have m : (∏ k∈(univ.erase i).erase j,pairing (f k) (f (Equiv.swap i j k)))=1 := by
    apply prod_eq_one
    intro k hk
    have t := mem_erase.mp hk
    rw [Equiv.swap_apply_of_ne_of_ne (mem_erase.mp t.2).1 t.1,h]
  rw [m,mul_one,sq]

#print axioms product_at
#print axioms product_inner
#print axioms product_unit
#print axioms product_fixed
#print axioms product_swap
#print axioms product_cost
end ScoreOrbit

namespace ScoreOrbit
open Finset

variable {α : Type*} [Fintype α]

structure SpinPlane (α : Type*) [Fintype α] where
  a : α → ℝ
  d : α → ℝ
  ha : pairing a a=1
  hd : pairing d d=1
  ad : pairing a d=0

variable (P : SpinPlane α)
noncomputable def rotate (t : ℝ) := fun x => Real.cos t*P.a x+Real.sin t*P.d x

theorem ray_overlap (s t : ℝ) : pairing (rotate P s) (rotate P t)=Real.cos (s-t) := by
  have e :
      pairing (rotate P s) (rotate P t)=
      Real.cos s*Real.cos t*pairing P.a P.a+Real.cos s*Real.sin t*pairing P.a P.d +
      Real.sin s*Real.cos t*pairing P.d P.a+Real.sin s*Real.sin t*pairing P.d P.d := by
    unfold pairing rotate
    simp only [mul_sum,←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    ring
  rw [e,P.ha,P.hd,pairing_symm P.d P.a,P.ad,Real.cos_sub]
  ring

theorem ray_unit (s : ℝ) : pairing (rotate P s) (rotate P s)=1 := by
  rw [ray_overlap,sub_self,Real.cos_zero]

theorem ray_zero : rotate P 0=P.a := by
  funext i
  simp [rotate]

noncomputable def arcRays (θ : ℝ) (n : ℕ) (i : Fin (n+1)) :=
    rotate P ((i.val:ℝ)*θ/n)
noncomputable def arcTrial (θ : ℝ) (n : ℕ) := productSpin (arcRays P θ n)
noncomputable def strandX (n : ℕ) := pathTests n P.a P.ha
noncomputable def strandB (θ : ℝ) (n : ℕ) := testAt (posn n n) (rotate P θ) (ray_unit P θ)

theorem arc_unit (θ : ℝ) (n : ℕ) : ‖arcTrial P θ n‖=1 :=
  product_unit (fun _ => ray_unit P _)

theorem arc_start (θ : ℝ) (n : ℕ) :
    prob (strandX P n) (arcTrial P θ n) 0=1 := by
  have h : arcRays P θ n (posn n 0)=P.a := by
    simp [arcRays,posn,ray_zero]
  unfold prob strandX Probe.value arcTrial
  rw [path_probe _ _ _ _ (Nat.zero_le _),product_fixed P.ha h,product_unit (f:=arcRays P θ n)
    (fun _ => ray_unit P _),one_pow]

theorem arc_end (θ : ℝ) {n : ℕ} (pn : 0<n) :
    (strandB P θ n).value (arcTrial P θ n)=1 := by
  have h : arcRays P θ n (posn n n)=rotate P θ := by
    simp only [arcRays,posn,min_self]
    congr 1
    have g : 0<(n:ℝ) := by exact_mod_cast pn
    field_simp
  unfold strandB Probe.value arcTrial
  rw [product_fixed (ray_unit P θ) h,product_unit (f:=arcRays P θ n) (fun _ => ray_unit P _),one_pow]

theorem arc_exchange (θ : ℝ) {n i : ℕ} (hi : i<n) :
    fire (strandX P n) (arcTrial P θ n) i=Real.sin (θ/n)^2/2 := by
  change exchange (productSpin (arcRays P θ n))
    (reindexSpin α (Equiv.swap (posn n i) (posn n (i+1))))=_
  rw [product_cost (f:=arcRays P θ n) (fun _ => ray_unit P _) (posn_ne (j:=i+1) hi.le (by omega) (by omega))]
  unfold arcRays posn
  rw [ray_overlap]
  simp only [min_eq_left hi.le,min_eq_left (show i+1 ≤ n by omega),Nat.cast_add,Nat.cast_one]
  rw [show (i:ℝ)*θ/n-(i+1)*θ/n= -(θ/n) by ring,Real.cos_neg]
  linarith [Real.sin_sq_add_cos_sq (θ/n)]

theorem arc_budget (θ : ℝ) {n : ℕ} (pn : 0<n) :
    action (strandX P) (strandB P θ) (arcTrial P θ) n=n*Real.sin (θ/n)^2/2 := by
  have h : ∀ i∈range n,fire (strandX P n) (arcTrial P θ n) i=Real.sin (θ/n)^2/2 :=
    fun _ hi => arc_exchange P θ (mem_range.mp hi)
  unfold action bulk
  rw [arc_start,arc_end P θ pn,sum_congr rfl h,sum_const,nsmul_eq_mul,card_range]
  ring

#print axioms ray_overlap
#print axioms ray_unit
#print axioms ray_zero
#print axioms arc_unit
#print axioms arc_start
#print axioms arc_end
#print axioms arc_exchange
#print axioms arc_budget
end ScoreOrbit

namespace ScoreOrbit
open Finset

variable {α : Type*} [Fintype α]

open Filter Topology

noncomputable def chainForm (P : SpinPlane α) (θ : ℝ) (n : ℕ) (v : Strand n α) :=
    bulk (strandX P n) v+(1-prob (strandX P n) v 0)+(1-(strandB P θ n).value v)

noncomputable def spinMinimum (P : SpinPlane α) (θ : ℝ) (n : ℕ) :=
    sInf (chainForm P θ n '' Metric.sphere (0:Strand n α) 1)

variable (P : SpinPlane α) (θ : ℝ)

theorem chain_continuous (n : ℕ) : Continuous (chainForm P θ n) := by
  have f (i : ℕ) : Continuous (fire (strandX P n) · i) := by
    unfold fire exchange
    fun_prop
  have b : Continuous (bulk (strandX P n)) :=
    continuous_finsetSum _ (fun i _ => f i)
  have g (p : Probe (Strand n α)) : Continuous p.value :=
    (p.P.continuous_of_finiteDimensional.norm).pow 2
  exact (b.add (continuous_const.sub (g _))).add (continuous_const.sub (g _))

theorem spin_attained (n : ℕ) : ∃ v : Strand n α,
    ‖v‖=1 ∧ chainForm P θ n v=spinMinimum P θ n ∧
      ∀ w, ‖w‖=1 → chainForm P θ n v ≤ chainForm P θ n w := by
  let S := Metric.sphere (0:Strand n α) 1
  have ne : S.Nonempty := ⟨arcTrial P θ n,by simpa [S,Metric.mem_sphere] using arc_unit P θ n⟩
  obtain ⟨v,hv,m⟩ := (isCompact_sphere (0:Strand n α) 1).exists_isMinOn ne
    (chain_continuous P θ n).continuousOn
  have u : IsLeast (chainForm P θ n '' S) (chainForm P θ n v) := by
    refine ⟨⟨v,hv,rfl⟩,?_⟩
    rintro _ ⟨x,mx,rfl⟩
    exact m mx
  exact ⟨v,by simpa [Metric.mem_sphere] using hv,u.csInf_eq.symm,
    fun w e => m (by simpa [Metric.mem_sphere] using e)⟩

theorem strand_pin (n : ℕ) (w : Strand n α) :
    (strandB P θ n).P (((strandX P n).p n).P ((strandB P θ n).P w)) =
      Real.cos θ^2 • (strandB P θ n).P w := by
  unfold strandX strandB
  rw [path_probe n n _ _ le_rfl,slot_pin _ P.ha (ray_unit P θ)]
  have g := ray_overlap P θ 0
  rw [ray_zero,sub_zero] at g
  rw [pairing_symm,g]

theorem exchange_chain_limit (p : 0 ≤ θ) (a : θ ≤ Real.pi/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(spinMinimum P θ n/(n+2))) atTop (𝓝 (θ^2/2)) := by
  choose v hv he hm using spin_attained P θ
  have g : ∀ n : ℕ, 0<n → action (strandX P) (strandB P θ) v n ≤ n*Real.sin (θ/n)^2/2 := by
    intro n hn
    rw [←arc_budget P θ hn]
    exact hm n _ (arc_unit P θ n)
  have c := sharp_chain (strandX P) (strandB P θ) v hv p a (strand_pin P θ) g
  have k : spinMinimum P θ = action (strandX P) (strandB P θ) v := by
    funext n
    exact (he n).symm
  rw [k]
  exact add_two_limit c

#print axioms chain_continuous
#print axioms spin_attained
#print axioms strand_pin
#print axioms exchange_chain_limit
end ScoreOrbit

namespace ScoreOrbit
open Finset

variable {α : Type*} [Fintype α]

open Filter Topology

noncomputable def spinQuadratic (P : SpinPlane α) (θ : ℝ) (n : ℕ) (v : Strand n α) :=
    bulk (strandX P n) v+(‖v‖^2-prob (strandX P n) v 0)+(‖v‖^2-(strandB P θ n).value v)

noncomputable def complexMinimum (P : SpinPlane α) (θ : ℝ) (n : ℕ) :=
    sInf {z : ℝ | ∃ v w : Strand n α, ‖v‖^2+‖w‖^2=1 ∧
       spinQuadratic P θ n v+spinQuadratic P θ n w=z}

variable (P : SpinPlane α) (θ : ℝ) {n : ℕ}

theorem quadratic_unit {v : Strand n α} (h : ‖v‖=1) :
    spinQuadratic P θ n v=chainForm P θ n v := by
  unfold spinQuadratic chainForm
  rw [h,one_pow]

theorem quadratic_scale (v : Strand n α) (r : ℝ) :
    spinQuadratic P θ n (r • v)=r^2*spinQuadratic P θ n v := by
  have h : bulk (strandX P n) (r • v)=r^2*bulk (strandX P n) v := by
    unfold bulk
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    unfold fire exchange
    rw [map_smul,←smul_sub,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
    ring
  unfold spinQuadratic prob Probe.value
  rw [h]
  simp only [map_smul,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem quadratic_zero (n : ℕ) : spinQuadratic P θ n 0=0 := by
  simpa using quadratic_scale P θ (0:Strand n α) 0

theorem rayleigh_lower (v : Strand n α) :
    ‖v‖^2*spinMinimum P θ n ≤ spinQuadratic P θ n v := by
  by_cases e : v=0
  · simp [e,quadratic_zero]
  have p := norm_pos_iff.mpr e
  let z := ‖v‖⁻¹ • v
  have u : ‖z‖=1 := by
    unfold z
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ p.ne']
  obtain ⟨w,_,he,h⟩ := spin_attained P θ n
  have k := h z u
  rw [he,←quadratic_unit P θ u] at k
  have b := mul_le_mul_of_nonneg_left k (sq_nonneg ‖v‖)
  rw [←quadratic_scale,show ‖v‖ • z=v by unfold z; rw [smul_smul,mul_inv_cancel₀ p.ne',one_smul]] at b
  exact b

theorem real_imaginary_min (n : ℕ) : complexMinimum P θ n=spinMinimum P θ n := by
  unfold complexMinimum
  apply IsLeast.csInf_eq
  obtain ⟨v,h,g,_⟩ := spin_attained P θ n
  refine ⟨⟨v,0,by simp [h],by rw [quadratic_unit P θ h,quadratic_zero,g,add_zero]⟩,?_⟩
  rintro _ ⟨x,y,a,rfl⟩
  have r := add_le_add (rayleigh_lower P θ x) (rayleigh_lower P θ y)
  rwa [←add_mul,a,one_mul] at r

theorem complex_chain_limit (p : 0 ≤ θ) (a : θ ≤ Real.pi/2) :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(complexMinimum P θ n/(n+2))) atTop (𝓝 (θ^2/2)) := by
  simp only [real_imaginary_min]
  exact exchange_chain_limit P θ p a

#print axioms quadratic_unit
#print axioms quadratic_scale
#print axioms quadratic_zero
#print axioms rayleigh_lower
#print axioms real_imaginary_min
#print axioms complex_chain_limit
end ScoreOrbit

namespace ScoreOrbit
open Finset

open Filter Topology

noncomputable def zeroRay (i : Fin 8) : ℝ := if i=0 then 1 else 0
noncomputable def otherRay (i : Fin 8) : ℝ := if i=0 then 0 else -1/Real.sqrt 7
noncomputable def angle0 : ℝ := Real.arccos (1/8)
noncomputable def bitPlane : SpinPlane (Fin 8) where
  a := zeroRay
  d := otherRay
  ha := by simp [pairing,zeroRay]
  hd := by
    unfold pairing
    rw [Fin.sum_univ_succ]
    simp [otherRay]
    field_simp
    norm_num
  ad := by
    unfold pairing
    apply sum_eq_zero
    intro i _
    by_cases e : i=0 <;> simp [zeroRay,otherRay,e]

noncomputable def negateZero (i : Fin 8) : ℝ := if i=0 then -1 else 1
noncomputable def twoReflections (x : Fin 8 → ℝ) (i : Fin 8) : ℝ :=
  negateZero i*x i-(∑ j,negateZero j*x j)/4

theorem first_ray (i : Fin 8) :
    twoReflections zeroRay i = (if i=0 then -3 else 1)/4 := by
  unfold twoReflections
  rw [Fin.sum_univ_succ]
  by_cases e : i=0 <;> norm_num [e,negateZero,zeroRay]

theorem second_ray (i : Fin 8) :
    twoReflections (twoReflections zeroRay) i = (if i=0 then 1 else -3)/8 := by
  change negateZero i*twoReflections zeroRay i-
    (∑ j,negateZero j*twoReflections zeroRay j)/4=_
  rw [Fin.sum_univ_succ]
  simp only [first_ray]
  by_cases e : i=0 <;> norm_num [e,negateZero]

theorem cosine0 : Real.cos angle0=1/8 :=
  Real.cos_arccos (by norm_num) (by norm_num)

theorem angle0_limits : 0 ≤ angle0 ∧ angle0 ≤ Real.pi/2 :=
  ⟨Real.arccos_nonneg _,Real.arccos_le_pi_div_two.mpr (by norm_num)⟩

theorem sine0 : Real.sin angle0=3*Real.sqrt 7/8 := by
  have p := Real.sin_nonneg_of_nonneg_of_le_pi angle0_limits.1
    (angle0_limits.2.trans (by linarith [Real.pi_pos]))
  apply (sq_eq_sq₀ p (by positivity)).mp
  have e := Real.sin_sq_add_cos_sq angle0
  rw [cosine0] at e
  rw [div_pow,mul_pow,Real.sq_sqrt (by norm_num)]
  linarith

theorem transported_target :
    rotate bitPlane angle0=twoReflections (twoReflections zeroRay) := by
  funext i
  rw [rotate,second_ray,sine0,cosine0]
  by_cases e : i=0 <;> simp [bitPlane,zeroRay,otherRay,e]
  field_simp

theorem eight_level_limit :
    Tendsto (fun n : ℕ => (n:ℝ)^2*(complexMinimum bitPlane angle0 n/(n+2))) atTop
      (𝓝 (Real.arccos (1/8)^2/2)) :=
  complex_chain_limit _ _ angle0_limits.1 angle0_limits.2

#print axioms first_ray
#print axioms second_ray
#print axioms cosine0
#print axioms angle0_limits
#print axioms sine0
#print axioms transported_target
#print axioms eight_level_limit
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def tilt (P : Probe E) (v : E) := Real.arccos ‖P.P v‖

theorem tilt_complement (P : Probe E) {v : E} (h : ‖v‖=1) :
    Real.sin (tilt P v)=‖v-P.P v‖ := by
  rw [tilt,Real.sin_arccos,←Probe.value,←pin_complement P h,Real.sqrt_sq (norm_nonneg _)]

theorem tilt_cosine (P : Probe E) {v : E} (h : ‖v‖=1) :
    Real.cos (tilt P v)=‖P.P v‖ :=
  Real.cos_arccos (by linarith [norm_nonneg (P.P v)]) ((P.contraction v).trans h.le)

theorem real_decomp (P : Probe E) (v w : E) :
    ⟪v,w⟫_ℝ=⟪P.P v,P.P w⟫_ℝ+⟪v-P.P v,w-P.P w⟫_ℝ := by
  rw [inner_sub_left,inner_sub_right,inner_sub_right,P.symm]
  rw [P.proj,P.symm]
  ring

theorem tilt_distance (P : Probe E) {v w : E} (h : ‖v‖=1) (g : ‖w‖=1) :
    tilt P v-tilt P w ≤ Real.arccos ⟪v,w⟫_ℝ := by
  by_cases d : tilt P v-tilt P w ≤ 0
  · exact d.trans (Real.arccos_nonneg _)
  have b : tilt P v-tilt P w ≤ Real.pi :=
    (sub_le_self _ (Real.arccos_nonneg _)).trans (Real.arccos_le_pi _)
  have m : ⟪v,w⟫_ℝ ≤ Real.cos (tilt P v-tilt P w) := by
    rw [real_decomp P,Real.cos_sub,tilt_cosine P h,tilt_cosine P g,tilt_complement P h,
      tilt_complement P g]
    exact add_le_add ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
      ((le_abs_self _).trans (abs_real_inner_le_norm _ _))
  have a := Real.antitone_arccos m
  rwa [Real.arccos_cos (not_le.mp d).le b] at a

theorem tilt_asin (P : Probe E) (v : E) :
    tilt P v = Real.arcsin (Real.sqrt (1-P.value v)) :=
  Real.arccos_eq_arcsin (norm_nonneg _)

theorem exchange_asin {v : E} (h : ‖v‖=1) (S : E ≃ₗᵢ[ℝ] E) :
    Real.arccos ⟪v,S v⟫_ℝ=2*Real.arcsin (Real.sqrt (exchange v S)) := by
  have t := exchange_nonneg v S
  have y := abs_real_inner_le_norm v (S v)
  rw [S.norm_map,h,one_mul] at y
  have m := (abs_le.mp y).1
  have l : exchange v S ≤ 1 := by
    rw [exchange_formula,h]; linarith
  have eq : Real.cos (2*Real.arcsin (Real.sqrt (exchange v S)))=⟪v,S v⟫_ℝ := by
    rw [Real.cos_two_mul, Real.cos_arcsin, Real.sq_sqrt t,Real.sq_sqrt (by linarith),exchange_formula,h]
    ring
  conv_lhs => rw [←eq]
  exact Real.arccos_cos (mul_nonneg (by norm_num) (Real.arcsin_nonneg.mpr (Real.sqrt_nonneg _)))
    (by linarith [Real.arcsin_le_pi_div_two (Real.sqrt (exchange v S))])

theorem tilt_target (P B : Probe E) {v : E} (h : ‖v‖=1)
    (b : 0 < ‖B.P v‖) (pin : ∀ w,B.P (P.P (B.P w))=(1/64:ℝ) • B.P w) :
    angle0-tilt P v ≤ Real.arcsin (Real.sqrt (1-B.value v)) := by
  let w := ‖B.P v‖⁻¹ • B.P v
  have g : ‖w‖=1 := by
    unfold w
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ b.ne']
  have a : B.P w=w := by unfold w; rw [map_smul,B.proj]
  have c := compressed_value B P pin w
  rw [a,Probe.value,Probe.value,a,g,one_pow,mul_one] at c
  have p : ‖P.P w‖=1/8 := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by norm_num)).mp
    rw [c]; norm_num
  have e : ⟪w,v⟫_ℝ=‖B.P v‖ := by
    unfold w
    rw [real_inner_smul_left,real_inner_comm,B.expect,Probe.value]
    field_simp
  have z := tilt_distance P g h
  rw [e,tilt,p,Real.arccos_eq_arcsin (norm_nonneg (B.P v))] at z
  exact z

#print axioms tilt_complement
#print axioms tilt_cosine
#print axioms real_decomp
#print axioms tilt_distance
#print axioms tilt_asin
#print axioms exchange_asin
#print axioms tilt_target
end ScoreOrbit

namespace ScoreOrbit
open Finset

theorem angle_sandwich : (1444:ℝ)/1000 < angle0 ∧ angle0<1446/1000 := by
  have b : Real.arcsin (1/8) ≤ 126/1000 := by
    apply (Real.arcsin_le_iff_le_sin (by norm_num : (1/8:ℝ)∈Set.Icc (-1) 1)
      (show (126/1000:ℝ) ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
        exact ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩)).mpr
    linarith [Real.sin_ge_sub_cube (by norm_num : (0:ℝ) ≤ 126/1000)]
  have a : (1:ℝ)/8 ≤ Real.arcsin (1/8) := by
    have e := Real.sin_le (Real.arcsin_nonneg.mpr (by norm_num : (0:ℝ) ≤ 1/8))
    rwa [Real.sin_arcsin (by norm_num) (by norm_num)] at e
  rw [angle0,Real.arccos_eq_pi_div_two_sub_arcsin]
  constructor <;> linarith [Real.pi_gt_d4,Real.pi_lt_d4]

theorem small_arcsin {x : ℝ} (p : 0 ≤ x) (q : x ≤ 14/100) :
    Real.arcsin (Real.sqrt x) ≤ (103/100)*Real.sqrt x := by
  have a := Real.sqrt_nonneg x
  have b := Real.sq_sqrt p
  have t : Real.sqrt x ≤ 1 := by nlinarith
  have f : 0 ≤ (103/100)*Real.sqrt x := by positivity
  apply (Real.arcsin_le_iff_le_sin ⟨by linarith,t⟩
    (show (103/100)*Real.sqrt x ∈ Set.Icc (-(Real.pi/2)) (Real.pi/2) by
      exact ⟨by linarith [Real.pi_gt_three],by linarith [Real.pi_gt_three]⟩)).mpr
  linarith only [a,Real.sin_ge_sub_cube f,mul_le_mul_of_nonneg_right (b.le.trans q) a]

theorem angle_sum_price {t h u w e : ℝ} (pt : 0<t)
    (p : (1.444:ℝ) ≤ (103/100)*(u+w+2*h)) (c : h^2 ≤ t*e) :
    (1.444:ℝ)^2 ≤ (103/100)^2*(2+4*t)*(u^2+w^2+e) := by
  have h1 : (u+w+2*h)^2 ≤ (2+4*t)*(u^2+w^2+e) := by
    apply le_of_mul_le_mul_left _ pt
    have a := mul_le_mul_of_nonneg_left c (show 0 ≤ 2+4*t by positivity)
    have b := sq_nonneg (h-2*t*u)
    have d := sq_nonneg (h-2*t*w)
    have f := mul_nonneg pt.le (sq_nonneg (u-w))
    linarith only [a,b,d,f]
  have k := pow_le_pow_left₀ (by norm_num) p 2
  rw [mul_pow] at k
  linarith

theorem angle_consequence {t l : ℝ} (n : 3 ≤ t) (p : 0 ≤ l)
    (a : (1.444:ℝ)^2 ≤ (103/100)^2*(2+4*t)*l) : 42/100 ≤ t*l := by
  linarith only [a,mul_le_mul_of_nonneg_right n p]

#print axioms angle_sandwich
#print axioms small_arcsin
#print axioms angle_sum_price
#print axioms angle_consequence
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {T : ℕ}

variable (X : ArrayTest E T) {v : E} (hv : ‖v‖=1)

noncomputable def rootCost (i : ℕ) (v : E) := Real.sqrt (fire X v i)

theorem root_charge (v : E) :
    (∑ i ∈ range T, rootCost X i v)^2 ≤ T*bulk X v := by
  have g := sum_mul_sq_le_sq_mul_sq (range T) (fun _ => (1:ℝ)) (fun i => rootCost X i v)
  have h : ∀ i, rootCost X i v ^2=fire X v i := fun i =>
    Real.sq_sqrt (exchange_nonneg _ _)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,card_range,h] at g
  exact g

include hv

theorem sum_tilt (m : bulk X v ≤ 14/100) :
    tilt (X.p T) v-tilt (X.p 0) v ≤
      2*(103/100)*∑ i∈range T,rootCost X i v := by
  let f := fun j => tilt (X.p j) v
  change f T-f 0 ≤ _
  rw [←sum_range_sub f T,mul_sum]
  apply sum_le_sum
  intro i hi
  have g : 0 ≤ fire X v i := exchange_nonneg _ _
  have k : fire X v i ≤ bulk X v :=
    single_le_sum (f:=fire X v) (fun _ _ => exchange_nonneg _ _) hi
  have a := tilt_distance (X.p i) (((X.s i).norm_map v).trans hv) hv
  have t : tilt (X.p i) (X.s i v) = tilt (X.p (i+1)) v := by
    unfold tilt
    rw [X.flipL _ (mem_range.mp hi) _,LinearIsometryEquiv.norm_map]
  rw [t,real_inner_comm,exchange_asin hv] at a
  change tilt (X.p (i+1)) v-tilt (X.p i) v ≤ 2*(103/100)*Real.sqrt (fire X v i)
  exact a.trans (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left (small_arcsin g (k.trans m)) (by norm_num))

theorem finite_floor (B : Probe E)
    (pin : ∀ w,B.P ((X.p T).P (B.P w))=(1/64:ℝ) • B.P w)
    (size : 3 ≤ T) : (42:ℝ)/100 ≤
      T*(bulk X v+(1-prob X v 0)+(1-B.value v)) := by
  have nt : (3:ℝ) ≤ T := by exact_mod_cast size
  have nu := prob_nonnegative (X.p 0) hv
  have nw := prob_nonnegative B hv
  have nb := bulk_nonneg X v
  unfold prob
  by_cases z : bulk X v+(1-(X.p 0).value v)+(1-B.value v) ≤ 14/100
  · have e : 0 < ‖B.P v‖ := by
      unfold Probe.value at z
      unfold Probe.value at nu
      nlinarith [norm_nonneg (B.P v)]
    have s := sum_tilt X hv (by linarith)
    have m := tilt_target (X.p T) B hv e pin
    rw [tilt_asin (X.p 0) v] at s
    have h : (1.444:ℝ) ≤ (103/100)*(Real.sqrt (1-(X.p 0).value v) +
        Real.sqrt (1-B.value v) + 2*∑ i∈range T,rootCost X i v) := by
      linarith only [angle_sandwich.1,s,m,small_arcsin nu (by linarith),small_arcsin nw (by linarith)]
    have g := angle_sum_price (by linarith : 0<(T:ℝ)) h (root_charge X v)
    rw [Real.sq_sqrt nu,Real.sq_sqrt nw] at g
    exact angle_consequence nt (by linarith) (by linarith only [g])
  · exact le_trans (by norm_num : (42:ℝ)/100 ≤ 3*(14/100)) (mul_le_mul nt
      (not_le.mp z).le (by norm_num) (by positivity))

omit hv in
theorem eight_level_floor {n : ℕ} (s : 3 ≤ n) :
    (42:ℝ)/100 ≤ n*complexMinimum bitPlane angle0 n := by
  rw [real_imaginary_min]
  obtain ⟨w,h,e,_⟩ := spin_attained bitPlane angle0 n
  have g := strand_pin bitPlane angle0 n
  rw [cosine0,show (1/8:ℝ)^2=1/64 by norm_num] at g
  rw [←e]
  exact finite_floor _ h _ g s

#print axioms root_charge
#print axioms sum_tilt
#print axioms finite_floor
#print axioms eight_level_floor
end ScoreOrbit

namespace ScoreOrbit
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem two_rows (x y : E) : ‖x+y‖^2 ≤ 2*(‖x‖^2+‖y‖^2) := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_sub_sq_real] at h
  rw [norm_add_sq_real]
  linarith

theorem leak_control {ι : Type*} (s : Finset ι) (p : ι → ℝ)
    (x y : ι → E) (h : ∀ i∈s, 0<p i) :
    |∑ i∈s,⟪x i,y i⟫_ℝ|^2 ≤
       (∑ i∈s, p i*‖x i‖^2)*(∑ i∈s, ‖y i‖^2/p i) := by
  let f := fun i => Real.sqrt (p i)*‖x i‖
  let g := fun i => ‖y i‖/Real.sqrt (p i)
  have z : |∑ i∈s,⟪x i,y i⟫_ℝ| ≤ ∑ i∈s,f i*g i := by
    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum ?_)
    intro i hi
    refine (abs_real_inner_le_norm _ _).trans ?_
    have e := Real.sqrt_pos.mpr (h i hi)
    unfold f g
    exact le_of_eq (by field_simp)
  have t := (pow_le_pow_left₀ (abs_nonneg _) z 2).trans (sum_mul_sq_le_sq_mul_sq s f g)
  have a : ∀ i∈s,f i^2=p i*‖x i‖^2 :=
    fun i hi => by unfold f; rw [mul_pow,Real.sq_sqrt (h i hi).le]
  have b : ∀ i∈s,g i^2=‖y i‖^2/p i :=
    fun i hi => by unfold g; rw [div_pow,Real.sq_sqrt (h i hi).le]
  rwa [sum_congr rfl a,sum_congr rfl b] at t

theorem loss_complete {x c p u s : ℝ}
    (a : 0<c) (b : x^2 ≤ u*s) (t : 0 ≤ u) (sn : 0 ≤ s) :
    -(p^2*s/c) ≤ c*u+2*p*x := by
  by_cases z : 0<u
  · field_simp
    apply le_of_mul_le_mul_left _ z
    nlinarith only [mul_le_mul_of_nonneg_left b (sq_nonneg p),sq_nonneg (c*u+p*x)]
  have hu : u=0 := (not_lt.mp z).antisymm t
  rw [hu,zero_mul] at b
  have : x=0 := by nlinarith
  subst x
  rw [hu]
  simp
  exact div_nonneg (mul_nonneg (sq_nonneg _) (by assumption)) a.le

theorem scaled_weight {T ρ p : ℝ} (h : 3 ≤ T) (u : 0 ≤ p)
    (e : ρ=p*T^2) : 3*p*(191*T+15) ≤ 196*ρ := by
  rw [e]
  have g : 3*(191*T+15) ≤ 196*T^2 := by nlinarith
  linarith only [mul_le_mul_of_nonneg_left g u]

theorem control_mean {T p ρ w a e s x m : ℝ}
    (h : 3 ≤ T) (z : 0 ≤ p) (r : ρ=p*T^2) (cap : ρ ≤ 1/24576)
    (bad : 0 ≤ w) (pay : w ≤ 3*a) (raw : e ≤ 1)
    (sn : 0 ≤ s) (cross : x^2 ≤ a*s)
    (q : a+p*(e*(1-w)+2*x-(191*T+14)*w) ≤ m) :
    p*e-p^2*s/(1-196*ρ) ≤ m := by
  have g := scaled_weight h z r
  have an : 0 ≤ a := by linarith
  have f := loss_complete (p:=p) (by linarith : 0<1-196*ρ) cross an sn
  have L : p*(e+191*T+14)*w ≤ 196*ρ*a := by
    have b : p*(e+191*T+14) ≤ p*(191*T+15) := by
      exact mul_le_mul_of_nonneg_left (by linarith) z
    have t : 0 ≤ p*(191*T+15) := mul_nonneg z (by linarith)
    linarith only [mul_le_mul_of_nonneg_right b bad,mul_le_mul_of_nonneg_left pay t,
       mul_le_mul_of_nonneg_right g an]
  linarith only [q,L,f]

theorem row_counts {T edge defect pin : ℝ}
    (n : 3 ≤ T) (a : edge ≤ 5165725/1024)
    (b : defect ≤ 67095885511/16777216) (c : pin ≤ 294) :
    (T-1)*edge+defect+2*pin ≤ 5045*T ∧ T*edge+2*pin ≤ 5241*T := by
  constructor <;> nlinarith

#print axioms two_rows
#print axioms leak_control
#print axioms loss_complete
#print axioms scaled_weight
#print axioms control_mean
#print axioms row_counts
end ScoreOrbit

namespace ScoreOrbit
open Finset

noncomputable def oldR : ℝ := 7/(32*6*4096^2)
noncomputable def newR : ℝ := 1/24576
noncomputable def newFloor : ℝ := (27/28)*newR*(42/100-5045/(24576-196))
noncomputable def oldCap : ℝ := 228/100000000000
noncomputable def scaledGap (T t m g : ℝ) := T^3*(m-g)/(1+t)

theorem price_arithmetic :
    0 < oldR ∧ oldR < newR ∧ 3600*oldCap < newFloor ∧
      1/200000 < (3/5)*newFloor ∧ 0<newFloor := by
  norm_num [oldR,oldCap,newR,newFloor]

theorem old_weight {T : ℝ} (h : 3 ≤ T) :
    let Δ := 7/(8*(2+4*T)*(T+2))
    let t := 2*Δ/(6*4096)
    (t/8192)*T^2 ≤ oldR := by
  dsimp
  have p : 0<T := by linarith
  unfold oldR
  field_simp
  linarith

theorem new_weight {T : ℝ} (h : 3 ≤ T) :
    let t := 1/(3*T^2)
    0 ≤ t ∧ t ≤ 1/27 ∧ t/8192*T^2=newR := by
  have p : 0<T := by linarith
  dsimp
  unfold newR
  refine ⟨by positivity,?_,?_⟩
  · field_simp
    nlinarith
  · field_simp
    ring

theorem rescale_loss {T p ρ m e s : ℝ}
    (hp : 0<T) (r : ρ=p*T^2)
    (b : p*e-p^2*(s*T)/(1-196*ρ) ≤ m) :
    ρ*(T*e-ρ*s/(1-196*ρ)) ≤ T^3*m := by
  rw [r] at b ⊢
  exact le_trans (le_of_eq (by ring)) (mul_le_mul_of_nonneg_left b (pow_nonneg hp.le 3))

theorem score_lower {T t e m g : ℝ} (h : 3 ≤ T) (tj : t=1/(3*T^2))
    (f : 42/100 ≤ T*e) (base : g ≤ 0)
    (low : (t/8192)*e-(t/8192)^2*(5045*T)/(1-196*newR) ≤ m) :
    newFloor ≤ scaledGap T t m g := by
  have p : 0<T := by linarith
  have a := new_weight h
  dsimp only at a
  rw [←tj] at a
  have b := rescale_loss p a.2.2.symm low
  unfold scaledGap
  rw [le_div_iff₀ (by linarith [a.1] : 0<1+t)]
  have d := mul_le_mul_of_nonneg_right base (pow_nonneg p.le 3)
  unfold newR at b
  unfold newFloor newR
  linarith only [f,b,d,a.2.1]

theorem score_upper {T t e m g ρ : ℝ} (h : 3 ≤ T) (tp : 0 ≤ t)
    (r : ρ=t/8192*T^2) (s : ρ ≤ oldR)
    (f : T*e ≤ 1046/1000) (base : -((t/8192)^2*(5241*T)/(1-196*ρ)) ≤ g)
    (high : m ≤ t/8192*e) :
    scaledGap T t m g ≤ oldCap := by
  have p : 0<T := by linarith
  have q : 0 ≤ ρ := by rw [r]; positivity
  have z : 0 < 1-196*oldR := by norm_num [oldR]
  have b := rescale_loss (e:=0) (s:=5241) p r
    (show (t/8192)*0-(t/8192)^2*(5241*T)/(1-196*ρ) ≤ g by simpa only [mul_zero,zero_sub] using base)
  have u : T^3*m ≤ ρ*(1046/1000) := by
    have k := mul_le_mul_of_nonneg_left f q
    rw [r] at k ⊢
    linarith only [k,mul_le_mul_of_nonneg_left high (pow_nonneg p.le 3)]
  have e1 : ρ*5241/(1-196*ρ) ≤ oldR*5241/(1-196*oldR) := by
    gcongr
    norm_num [oldR]
  have e2 := mul_le_mul s e1 (by
    have z' : 0<1-196*ρ := by linarith
    positivity) price_arithmetic.1.le
  unfold scaledGap
  rw [div_le_iff₀ (by linarith : 0 < 1+t)]
  simp only [mul_zero,zero_sub,mul_neg] at b
  unfold oldCap
  unfold oldR at s e2
  linarith only [tp,s,b,u,e2]

theorem price_gain {T new old : ℝ} (nt : 3 ≤ T)
    (h : newFloor ≤ T^3*(T+2)*new) (c : T^3*(T+2)*old ≤ oldCap) :
    3600*old < new ∧ 1/(200000*T^4)<new := by
  have p : 0<T := by linarith
  obtain ⟨_,_,a,b,d⟩ := price_arithmetic
  constructor
  · apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ T^3*(T+2))
    linarith only [h,c,a]
  have g := mul_le_mul_of_nonneg_right nt d.le
  field_simp
  apply lt_of_mul_lt_mul_left _ (by positivity : 0 ≤ T+2)
  linarith only [b,g,mul_le_mul_of_nonneg_right h p.le,mul_lt_mul_of_pos_right b p]

#print axioms price_arithmetic
#print axioms old_weight
#print axioms new_weight
#print axioms rescale_loss
#print axioms score_lower
#print axioms score_upper
#print axioms price_gain
end ScoreOrbit

namespace ScoreOrbit
open Finset

theorem mark_margin :
    (9:ℝ)^6/256-99020504241/67108864 > 600 ∧
    (400315041:ℝ)/131072 < 3055 ∧
    (1248573933:ℝ)/2097152-306043861125/1073741824=333225992571/1073741824 := by
  norm_num

theorem touches_bound {b : ℝ} (h : 1 ≤ b) :
    24*b*3055+2*16 ≤ (300*Real.sqrt b)^2 := by
  rw [mul_pow,Real.sq_sqrt (by linarith)]
  linarith

theorem half_gap {L x y : ℝ} (pos : 0<L) (a : 0 ≤ x) (b : 0 ≤ y)
    (u : x ≤ L) (v : y ≤ L) (sq : 600 ≤ x^2-y^2) :
    300/L ≤ x-y := by
  have k : y ≤ x := by nlinarith
  rw [div_le_iff₀ pos]
  nlinarith only [sq,mul_le_mul_of_nonneg_right (add_le_add u v) (sub_nonneg.mpr k)]

theorem tail_step {β L α d x y u v : ℝ}
    (pos : 0<L) (p : 0<α) (z : 0 ≤ β) (small : β*L^3 ≤ α)
    (b : 300/L ≤ x-y)
    (c : β*x-8*β^2*L^2/α ≤ u) (e : v ≤ β*y+8*β^2*L^2/α)
    (h : u-v ≤ d) : 284*β/L ≤ d := by
  have k : 8*β^2*L^2/α ≤ 8*β/L := by
    field_simp
    nlinarith only [mul_le_mul_of_nonneg_left small z]
  rw [div_le_iff₀ pos] at b ⊢
  have g : 284*β/L ≤ β*x-8*β^2*L^2/α-(β*y+8*β^2*L^2/α) := by
    rw [div_le_iff₀ pos]
    have j := mul_le_mul_of_nonneg_left b z
    rw [le_div_iff₀ pos] at k
    linarith only [j,k]
  rw [div_le_iff₀ pos] at g
  exact g.trans (mul_le_mul_of_nonneg_right ((sub_le_sub c e).trans h) pos.le)

theorem pair_count {T b g : ℝ} (u : 1 ≤ b) (v : 48*b ≤ T)
    (h : T-g ≤ b*(g+1)) (p : 0 ≤ g) :
    T ≤ 4*b*g ∧ T ≤ 2*(T-24*b) := by
  constructor
  · nlinarith
  · linarith

theorem reference_cost {T b g cost lower : ℝ} (u : 1 ≤ b) (v : 48*b ≤ T)
    (h : T-g ≤ b*(g+1)) (p : 0 ≤ g) (m : 0 ≤ lower)
    (d : g*(T-24*b)*lower ≤ 2*T^2*cost) :
    lower/(16*b) ≤ cost := by
  obtain ⟨c,k⟩ := pair_count u v h p
  have hp : 0<T := by linarith
  have bp : 0<b := by linarith
  rw [div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (by positivity : 0<T^2)
  have z := mul_le_mul c k hp.le (by positivity)
  linarith only [mul_le_mul_of_nonneg_right z m,mul_le_mul_of_nonneg_left d bp.le]

#print axioms mark_margin
#print axioms touches_bound
#print axioms half_gap
#print axioms tail_step
#print axioms pair_count
#print axioms reference_cost
end ScoreOrbit

namespace ScoreOrbit
open Finset

theorem energy_control {d e w : ℝ}
    (b : w^2 ≤ d/((157/100):ℝ)^2) (h : d-((145/100:ℝ)^2+47000*oldR)*w^2 ≤ 2*e) :
    (145/1000)*d ≤ 2*e := by
  unfold oldR at h
  field_simp at b h ⊢
  linarith [sq_nonneg w]

theorem field_error {s E τ u w : ℝ}
    (p : 0 ≤ τ) (cost : w^2 ≤ 6*E)
    (cap : u-s ≤ 8400*w) :
    -(τ*s)-(3/2)*τ^2*8400^2 ≤ E-τ*u := by
  linarith only [sq_nonneg (w-3*τ*8400),cost,mul_le_mul_of_nonneg_left cap p]

theorem shift_control {h d τ : ℝ}
    (p : 0 ≤ τ) (hd : 0 ≤ h) (pd : 0 ≤ d)
    (a : (145/1000)*d^2 ≤ 2*8400*τ*h*d) : d ≤ (2*8400*τ/(145/1000))*h := by
  rcases pd.eq_or_lt with e|e
  · rw [←e]
    positivity
  apply le_of_mul_le_mul_left _ e
  linarith

theorem path_control {d τ : ℝ} (p : 0 ≤ τ) (pd : 0 ≤ d)
    (a : (145/1000)*d^2 ≤ τ*8400*d/(157/100)) : d ≤ τ*8400/((157/100)*(145/1000)) := by
  rcases pd.eq_or_lt with e|e
  · rw [←e]
    positivity
  apply le_of_mul_le_mul_left _ e
  field_simp at a ⊢
  linarith

theorem profile_errors :
    let d := oldR*8400/((157/100)*(145/1000))
    let h := 2*8400*oldR/(145/1000)
    let v := d*(1+(145/100)^2+2*1.45)+oldR*8400
    2*8400*d < 1.35 ∧
    2*(8400*(h+v)+58000*1.45*d)<27 ∧
    (3/2)*oldR*8400^2<0.24 ∧
    (1.446:ℝ)^2+2*oldR*5300<1.448^2 ∧ 1.448+oldR*8400<1.45 := by
  norm_num [oldR]

theorem profile_lower {q f : ℝ}
    (u : f ≤ -1.36) (v : |q-f| ≤ 1.35) : q<0 := by
  linarith [(abs_le.mp v).2]

theorem profile_upper {q f : ℝ}
    (u : 1.36 ≤ f) (v : |q-f| ≤ 1.35) : 0<q := by
  linarith [(abs_le.mp v).1]

theorem profile_slope {q Q f F x y : ℝ} (p : x<y)
    (u : 2600*(y-x) ≤ F-f) (v : |(Q-F)-(q-f)| ≤ 27*(y-x)) : q<Q := by
  linarith [(abs_le.mp v).1]

theorem profile_single_root {q : ℝ → ℝ} {l r : ℝ} (p : l<r)
    (c : ContinuousOn q (Set.Icc l r)) (u : q l<0) (v : 0<q r)
    (s : StrictMonoOn q (Set.Icc l r)) :
    ∃! x, x∈Set.Ioo l r ∧ q x=0 := by
  obtain ⟨x,hx,e⟩ := intermediate_value_Icc p.le c (show (0:ℝ)∈Set.Icc (q l) (q r) from ⟨u.le,v.le⟩)
  have a : l<x := hx.1.lt_of_ne (fun h => u.ne (h ▸ e))
  have b : x<r := hx.2.lt_of_ne (fun h => v.ne' (h ▸ e))
  refine ⟨x,⟨⟨a,b⟩,e⟩,?_⟩
  intro y h
  exact s.injOn (Set.Ioo_subset_Icc_self h.1) hx (h.2.trans e.symm)

#print axioms energy_control
#print axioms field_error
#print axioms shift_control
#print axioms path_control
#print axioms profile_errors
#print axioms profile_lower
#print axioms profile_upper
#print axioms profile_slope
#print axioms profile_single_root
end ScoreOrbit

