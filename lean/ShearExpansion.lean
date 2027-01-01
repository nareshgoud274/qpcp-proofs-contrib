import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
namespace ShearExpansion
open Finset

abbrev Grid (n : ℕ) := ZMod n × ZMod n

variable {n : ℕ} [NeZero n]

def horizontal (j : ℤ) : Grid n ≃ Grid n where
  toFun v := (v.1+j*v.2,v.2)
  invFun v := (v.1-j*v.2,v.2)
  left_inv v := by simp
  right_inv v := by simp

def vertical (j : ℤ) : Grid n ≃ Grid n where
  toFun v := (v.1,v.2+j*v.1)
  invFun v := (v.1,v.2-j*v.1)
  left_inv v := by simp
  right_inv v := by simp

def east : Grid n ≃ Grid n where
  toFun v := (v.1+1,v.2)
  invFun v := (v.1-1,v.2)
  left_inv v := by simp
  right_inv v := by simp

def north : Grid n ≃ Grid n where
  toFun v := (v.1,v.2+1)
  invFun v := (v.1,v.2-1)
  left_inv v := by simp
  right_inv v := by simp

noncomputable def mass (f : Grid n → ℂ) := ∑ x, ‖f x‖^2
noncomputable def move (p : Grid n ≃ Grid n) (f : Grid n → ℂ) :=
  ∑ x, ‖f (p x)-f x‖^2

end ShearExpansion


namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

noncomputable def character (a v : Grid n) :=
    ZMod.stdAddChar (a.1*v.1+a.2*v.2)
noncomputable def spectrum (f : Grid n → ℂ) (a : Grid n) :=
    ∑ v, character a v * f v

theorem phase_mul (x : ZMod n) :
    (∑ a : ZMod n, ZMod.stdAddChar (a*x)) = if x=0 then (n : ℂ) else 0 := by
  rw [AddChar.sum_mulShift x (ZMod.isPrimitive_stdAddChar n),ZMod.card]
  split <;> simp

theorem plane_sum (v : Grid n) :
    (∑ a,character a v)= if v=0 then (n:ℂ)^2 else 0 := by
  rw [Fintype.sum_prod_type]
  simp only [character,AddChar.map_add_eq_mul,←mul_sum,←sum_mul,phase_mul]
  rcases v with ⟨u,w⟩
  simp only [Prod.mk_eq_zero]
  by_cases a : u=0 <;> by_cases b : w=0 <;> simp [a,b,pow_two]

theorem dual_product (a u v : Grid n) :
    character a u * (starRingEnd ℂ) (character a v) = character a (u-v) := by
  unfold character
  rw [←AddChar.map_neg_eq_conj,←AddChar.map_add_eq_mul]
  congr 1
  simp only [Prod.fst_sub,Prod.snd_sub]
  ring

theorem orthogonality (u v : Grid n) :
    (∑ a,character a u*(starRingEnd ℂ) (character a v))=
     if u=v then (n:ℂ)^2 else 0 := by
  simp only [dual_product,plane_sum,sub_eq_zero]

theorem complete_squares (f : Grid n → ℂ) :
    (∑ a,spectrum f a * (starRingEnd ℂ) (spectrum f a)) =
    (n:ℂ)^2 * ∑ v,f v*(starRingEnd ℂ) (f v) := by
  have h (a : Grid n) : spectrum f a*(starRingEnd ℂ) (spectrum f a)=
      ∑ u,∑ v, (character a u*(starRingEnd ℂ) (character a v)) *
       (f u*(starRingEnd ℂ) (f v)) := by
    simp only [spectrum,map_sum,map_mul,sum_mul,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro u _
    apply sum_congr rfl
    intro v _
    ring
  simp only [h]
  rw [sum_comm,mul_sum]
  apply sum_congr rfl
  intro u _
  rw [sum_comm]
  simp only [←sum_mul,orthogonality,ite_mul,zero_mul,sum_ite_eq,mem_univ,ite_true]

theorem fourier_mass (f : Grid n → ℂ) : mass (spectrum f) = (n:ℝ)^2*mass f := by
  have h := complete_squares f
  simp only [Complex.mul_conj,Complex.normSq_eq_norm_sq] at h
  unfold mass
  exact_mod_cast h

theorem missing_constant (f : Grid n → ℂ) (zero : ∑ v,f v=0) :
    spectrum f 0 = 0 := by
  simpa [spectrum,character] using zero

#print axioms phase_mul
#print axioms plane_sum
#print axioms dual_product
#print axioms orthogonality
#print axioms complete_squares
#print axioms fourier_mass
#print axioms missing_constant
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

theorem transform_difference (f : Grid n → ℂ) (p : Grid n ≃ Grid n) :
    (∑ a, ‖spectrum (f ∘ p) a - spectrum f a‖^2) = (n:ℝ)^2 * move p f := by
  simpa only [mass,move,spectrum,Function.comp_apply,mul_sub,sum_sub_distrib]
    using fourier_mass (fun v => f (p v)-f v)

theorem substitute (f : Grid n → ℂ) (p : Grid n ≃ Grid n) (a : Grid n) :
    spectrum (f ∘ p) a = ∑ v, character a (p.symm v) * f v := by
  rw [←Equiv.sum_comp p]
  simp [spectrum]

theorem transform_east (f : Grid n → ℂ) (a : Grid n) :
    spectrum (f ∘ east) a = ZMod.stdAddChar (-a.1) * spectrum f a := by
  rw [substitute,spectrum,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [←mul_assoc,character,character,←AddChar.map_add_eq_mul]
  congr 2
  simp [east]
  ring

theorem transform_north (f : Grid n → ℂ) (a : Grid n) :
    spectrum (f ∘ north) a = ZMod.stdAddChar (-a.2) * spectrum f a := by
  rw [substitute,spectrum,mul_sum]
  apply sum_congr rfl
  intro v _
  rw [←mul_assoc,character,character,←AddChar.map_add_eq_mul]
  congr 2
  simp [north]
  ring

theorem transform_horizontal (f : Grid n → ℂ) (j : ℤ) (a : Grid n) :
    spectrum (f ∘ horizontal j) a = spectrum f (vertical (-j) a) := by
  rw [substitute,spectrum]
  apply sum_congr rfl
  intro v _
  unfold character
  congr 2
  simp [horizontal,vertical]
  ring

theorem transform_vertical (f : Grid n → ℂ) (j : ℤ) (a : Grid n) :
    spectrum (f ∘ vertical j) a = spectrum f (horizontal (-j) a) := by
  rw [substitute,spectrum]
  apply sum_congr rfl
  intro v _
  unfold character
  congr 2
  simp [horizontal,vertical]
  ring

theorem reverse_move (p : Grid n ≃ Grid n) (f : Grid n → ℂ) :
    move p.symm f = move p f := by
  unfold move
  rw [←Equiv.sum_comp p (fun x => ‖f (p.symm x)-f x‖^2)]
  simp only [Equiv.symm_apply_apply]
  exact sum_congr rfl (fun i _ => by rw [norm_sub_rev])

omit [NeZero n] in
theorem reverse_v (j : ℤ) : (vertical (-j) : Grid n ≃ Grid n) = (vertical j).symm := by
  ext x <;> simp [vertical,sub_eq_add_neg]

omit [NeZero n] in
theorem reverse_h (j : ℤ) : (horizontal (-j) : Grid n ≃ Grid n) = (horizontal j).symm := by
  ext x <;> simp [horizontal,sub_eq_add_neg]

theorem shear_energy (j : ℤ) (f : Grid n → ℂ) :
    move (vertical j) (spectrum f) + move (horizontal j) (spectrum f) =
    (n:ℝ)^2 * (move (horizontal j) f + move (vertical j) f) := by
  rw [mul_add,←transform_difference,←transform_difference]
  simp only [transform_horizontal,transform_vertical,reverse_v,reverse_h]
  exact (congrArg₂ (· + ·) (reverse_move (vertical j) (spectrum f))
    (reverse_move (horizontal j) (spectrum f))).symm

#print axioms transform_difference
#print axioms substitute
#print axioms transform_east
#print axioms transform_north
#print axioms transform_horizontal
#print axioms transform_vertical
#print axioms reverse_move
#print axioms reverse_v
#print axioms reverse_h
#print axioms shear_energy
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

noncomputable def ang (z : ZMod n) :=
  2 * Real.pi * (z.valMinAbs : ℝ) / n

theorem angle_identity (z : ZMod n) :
    ZMod.stdAddChar z = Complex.exp ((ang z : ℂ) * Complex.I) := by
  calc
    _ = ZMod.stdAddChar (z.valMinAbs : ZMod n) := by rw [ZMod.coe_valMinAbs]
    _ = _ := by
      rw [ZMod.stdAddChar_coe]
      congr 1
      unfold ang
      push_cast
      ring

theorem unit_phase (z : ZMod n) : ‖ZMod.stdAddChar z‖=1 := by
  rw [angle_identity,Complex.norm_exp]
  simp

theorem phase_distance (z : ZMod n) :
    ‖ZMod.stdAddChar (-z)-1‖^2 = 2 - 2 * Real.cos (ang z) := by
  have h := congrArg (fun x : ℝ => x^2) (unit_phase z)
  have hr : (ZMod.stdAddChar z).re = Real.cos (ang z) := by
    rw [angle_identity,Complex.exp_ofReal_mul_I_re]
  simp only [Complex.sq_norm,Complex.normSq_apply] at h
  rw [AddChar.map_neg_eq_conj,Complex.sq_norm,Complex.normSq_apply]
  simp only [Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,
             Complex.one_re,Complex.one_im,←hr]
  nlinarith

theorem angle_bound (z : ZMod n) :
    |ang z| ≤ Real.pi := by
  have hz := ZMod.valMinAbs_mem_Ioc z
  rw [Set.mem_Ioc] at hz
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have ht : |(z.valMinAbs:ℝ)| * 2 ≤ n := by
    have hi : |z.valMinAbs| * 2 ≤ (n:ℤ) := by rw [abs_eq_max_neg]; omega
    exact_mod_cast hi
  unfold ang
  rw [abs_div,abs_mul,abs_of_pos hn,abs_of_pos (by positivity : 0 < 2*Real.pi),
    div_le_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

theorem angle_lower (z : ZMod n) (d : ℕ) (hd : 0 < d)
    (hz : (n:ℤ) ≤ (d:ℤ)*2*|z.valMinAbs|) :
    Real.pi / d ≤ |ang z| := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have hp : (0:ℝ) < d := by exact_mod_cast hd
  have ht : (n:ℝ) ≤ (d:ℝ)*2*|(z.valMinAbs:ℝ)| := by exact_mod_cast hz
  unfold ang
  rw [abs_div,abs_mul,abs_of_pos hn,abs_of_pos (by positivity : 0 < 2*Real.pi),
      div_le_div_iff₀ hp hn]
  nlinarith [mul_le_mul_of_nonneg_left ht Real.pi_pos.le]

theorem high8 (z : ZMod n) (hz : (n:ℤ) ≤ 8*|z.valMinAbs|) :
    2 - Real.sqrt 2 ≤ ‖ZMod.stdAddChar (-z) - 1‖^2 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_bound z)
    (angle_lower z 4 (by norm_num) (by norm_num; exact hz))
  push_cast at h
  rw [Real.cos_abs,Real.cos_pi_div_four] at h
  rw [phase_distance]
  linarith

theorem high6 (z : ZMod n) (hz : (n:ℤ) ≤ 6*|z.valMinAbs|) :
    1 ≤ ‖ZMod.stdAddChar (-z) - 1‖^2 := by
  have h := Real.cos_le_cos_of_nonneg_of_le_pi (by positivity) (angle_bound z)
    (angle_lower z 3 (by norm_num) (by norm_num; exact hz))
  push_cast at h
  rw [Real.cos_abs,Real.cos_pi_div_three] at h
  rw [phase_distance]
  linarith

#print axioms angle_identity
#print axioms unit_phase
#print axioms phase_distance
#print axioms angle_bound
#print axioms angle_lower
#print axioms high8
#print axioms high6
end ShearExpansion

namespace ShearExpansion
open Finset

/-- The two cones choose different signs on the diagonal. -/
def firstCone (x y : ℤ) := (-x < y ∧ y ≤ x) ∨ (x ≤ y ∧ y < -x)
def secondCone (x y : ℤ) := firstCone y (-x)
def sameSign (x y : ℤ) := (0<x ∧ 0<y) ∨ (x<0 ∧ y<0)

theorem cone_split (x y : ℤ) :
    (firstCone x y ∨ secondCone x y) ↔ (x ≠ 0 ∨ y ≠ 0) := by
  unfold secondCone firstCone
  omega

theorem cone_exclusion (x y : ℤ) :
    firstCone x y → secondCone x y → False := by
  unfold secondCone firstCone
  omega

theorem ordering (h x : ℤ) (hh : 2 ≤ h) :
    (0 ≤ x ∧ 2*x ≤ h*x) ∨ (x ≤ 0 ∧ h*x ≤ 2*x) := by
  rcases le_total 0 x with hx|hx
  · exact .inl ⟨hx,mul_le_mul_of_nonneg_right hh hx⟩
  · exact .inr ⟨hx,mul_le_mul_of_nonpos_right hh hx⟩

theorem turn_v (h x y : ℤ) (hh : 2 ≤ h) (hv : firstCone x y) :
    (secondCone x (y+h*x) ∧ sameSign x (y+h*x)) ∧
    (secondCone x (y-h*x) ∧ ¬sameSign x (y-h*x)) := by
  have := ordering h x hh
  unfold secondCone firstCone sameSign at *
  omega

theorem turn_h (h x y : ℤ) (hh : 2 ≤ h) (hv : secondCone x y) :
    (firstCone (x+h*y) y ∧ sameSign (x+h*y) y) ∧
    (firstCone (x-h*y) y ∧ ¬sameSign (x-h*y) y) := by
  have := ordering h y hh
  unfold secondCone firstCone sameSign at *
  omega

variable {n : ℕ}

def nearZero (h : ℤ) (z : ZMod n) :=
    2*(h+1)*|z.valMinAbs| < (n:ℤ)

theorem centered_pair (h : ℤ) (hh : 2 ≤ h) (x y : ZMod n)
    (hx : nearZero h x) (hy : nearZero h y) :
    |y.valMinAbs| * 2 + |h*x.valMinAbs| * 2 < (n:ℤ) := by
  unfold nearZero at hx hy
  rw [abs_mul,abs_of_nonneg (by omega : 0 ≤ h)]
  rcases le_total |x.valMinAbs| |y.valMinAbs| with he|he
  · nlinarith [mul_le_mul_of_nonneg_left he (by omega : 0 ≤ h)]
  · nlinarith

variable [NeZero n]

theorem centered_map (h : ℤ) (hh : 2 ≤ h) (x y : ZMod n)
    (hx : nearZero h x) (hy : nearZero h y) :
    (y+h*x).valMinAbs = y.valMinAbs+h*x.valMinAbs ∧
    (y-h*x).valMinAbs = y.valMinAbs-h*x.valMinAbs := by
  have hi := centered_pair h hh x y hx hy
  rw [abs_eq_max_neg,abs_eq_max_neg] at hi
  constructor <;> rw [ZMod.valMinAbs_spec,Set.mem_Ioc] <;> constructor
  · simp
  · omega
  · simp
  · omega

#print axioms cone_split
#print axioms cone_exclusion
#print axioms ordering
#print axioms turn_v
#print axioms turn_h
#print axioms centered_pair
#print axioms centered_map
end ShearExpansion

namespace ShearExpansion
open Finset

open scoped Classical
noncomputable def pay (P : Prop) (v : ℝ) := if P then v else 0

theorem pay_nonneg (P : Prop) (v : ℝ) (hv : 0 ≤ v) : 0 ≤ pay P v := by
  unfold pay
  split <;> linarith

/-- One directed edge can be charged from either end. The sign sorts the
target charges into two disjoint sets, and a high line can pay directly. -/
theorem one_edge (P Q R S T U H : Prop) (x y e a b c : ℝ)
    (hx : 0 ≤ x) (hy : 0 ≤ y) (hb : 0 ≤ b)
    (forward : P → ¬R ∧ S ∧ U ∧ ¬Q ∧ ¬H)
    (backward : Q → ¬S ∧ R ∧ ¬T ∧ ¬P ∧ ¬H)
    (he : 0 ≤ e) (h1 : a*x-b*y ≤ e) (h2 : a*y-b*x ≤ e)
    (hh : H → c*(x+y) ≤ e) :
    (pay P (a*x)-pay (R ∧ ¬T) (b*x)+pay H (c*x)) +
    (pay Q (a*y)-pay (S ∧ U) (b*y)+pay H (c*y)) ≤ e := by
  by_cases hp : P
  · obtain ⟨hr,hs,hu,hq,h⟩ := forward hp
    simpa [pay,hp,hq,hr,hs,hu,h] using h1
  by_cases hq : Q
  · obtain ⟨hs,hr,ht,_,h⟩ := backward hq
    simp only [pay,hp,hq,hs,hr,ht,h,not_false_eq_true,
      and_self,false_and,ite_true,ite_false]
    linarith
  have h3 := pay_nonneg (R ∧ ¬T) (b*x) (mul_nonneg hb hx)
  have h4 := pay_nonneg (S ∧ U) (b*y) (mul_nonneg hb hy)
  have z : pay H (c*x) + pay H (c*y) ≤ e := by
    by_cases h : H
    · simpa [pay,h,mul_add] using hh h
    · simpa [pay,h] using he
  rw [show pay P (a*x) = 0 by simp [pay,hp],show pay Q (a*y)=0 by simp [pay,hq]]
  linarith

theorem account {α : Type} [Fintype α] (p : α ≃ α)
    (P R T H : α → Prop) (m e : α → ℝ) (a b c : ℝ)
    (hm : ∀ x, 0 ≤ m x) (hb : 0 ≤ b)
    (excl : ∀ x, P x → ¬R x)
    (small : ∀ x, P x → ¬H x)
    (fixed : ∀ x, H (p x) ↔ H x)
    (forward : ∀ x, P x → R (p x) ∧ T (p x))
    (backward : ∀ x, P x → R (p.symm x) ∧ ¬T (p.symm x))
    (he : ∀ x, 0 ≤ e x)
    (h1 : ∀ x, a*m x-b*m (p x) ≤ e x)
    (h2 : ∀ x, a*m (p x)-b*m x ≤ e x)
    (hh : ∀ x, H x → c*(m x+m (p x)) ≤ e x) :
    ∑ x, (2*pay (P x) (a*m x) - pay (R x) (b*m x) +
      2*pay (H x) (c*m x)) ≤ ∑ x, e x := by
  let u := fun x => pay (P x) (a*m x)-pay (R x ∧ ¬T x) (b*m x)+pay (H x) (c*m x)
  let v := fun x => pay (P x) (a*m x)-pay (R x ∧ T x) (b*m x)+pay (H x) (c*m x)
  have split (x) : 2*pay (P x) (a*m x) - pay (R x) (b*m x) +
      2*pay (H x) (c*m x) = u x + v x := by
    unfold u v
    have z (y : ℝ) : pay False y = 0 := by simp [pay]
    by_cases ht : T x <;>
      simp only [ht,not_true_eq_false,not_false_eq_true,and_true,and_false,z] <;> ring
  simp_rw [split]
  rw [sum_add_distrib,←Equiv.sum_comp p v,←sum_add_distrib]
  apply sum_le_sum
  intro x _
  dsimp [u,v]
  rw [fixed]
  apply one_edge _ _ _ _ _ _ _ _ _ _ _ _ _ (hm x) (hm (p x)) hb _ _
    (he x) (h1 x) (h2 x) (hh x)
  · intro hx
    obtain ⟨hr,ht⟩ := forward x hx
    exact ⟨excl x hx,hr,ht,fun h => excl _ h hr,small x hx⟩
  · intro hx
    have h := backward (p x) hx
    rw [Equiv.symm_apply_apply] at h
    exact ⟨excl _ hx,h.1,h.2,fun h' => excl _ h' h.1,fun h' => small _ hx ((fixed _).2 h')⟩

#print axioms pay_nonneg
#print axioms one_edge
#print axioms account
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ}

def vCone (x : Grid n) := firstCone x.1.valMinAbs x.2.valMinAbs
def hCone (x : Grid n) := secondCone x.1.valMinAbs x.2.valMinAbs
def aligned (x : Grid n) := sameSign x.1.valMinAbs x.2.valMinAbs
def low (h : ℤ) (x : Grid n) := nearZero h x.1 ∧ nearZero h x.2
def vSelect (h : ℤ) (x : Grid n) := low h x ∧ vCone x
def hSelect (h : ℤ) (x : Grid n) := low h x ∧ hCone x
def farX (h : ℤ) (x : Grid n) := ¬nearZero h x.1
def farY (h : ℤ) (x : Grid n) := ¬nearZero h x.2

theorem alternatives (x : Grid n) :
    vCone x ∨ hCone x ↔ x ≠ 0 := by
  rw [vCone,hCone,cone_split]
  simp only [ne_eq,ZMod.valMinAbs_eq_zero]
  rcases x with ⟨x,y⟩
  simp only [Prod.mk_eq_zero,not_and_or]

theorem separate (x : Grid n) : vCone x → hCone x → False :=
  cone_exclusion _ _

variable [NeZero n]

theorem vertical_targets (h : ℤ) (hh : 2 ≤ h) (x : Grid n) (hx : vSelect h x) :
    (hCone (vertical h x) ∧ aligned (vertical h x)) ∧
    (hCone ((vertical h).symm x) ∧ ¬aligned ((vertical h).symm x)) := by
  have hc := centered_map h hh x.1 x.2 hx.1.1 hx.1.2
  simpa only [vertical,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,hCone,aligned,hc.1,hc.2]
    using turn_v h x.1.valMinAbs x.2.valMinAbs hh hx.2

theorem horizontal_targets (h : ℤ) (hh : 2 ≤ h) (x : Grid n) (hx : hSelect h x) :
    (vCone (horizontal h x) ∧ aligned (horizontal h x)) ∧
    (vCone ((horizontal h).symm x) ∧ ¬aligned ((horizontal h).symm x)) := by
  have hc := centered_map h hh x.2 x.1 hx.1.2 hx.1.1
  simpa only [horizontal,Equiv.coe_fn_mk,Equiv.coe_fn_symm_mk,vCone,aligned,hc.1,hc.2]
    using turn_h h x.1.valMinAbs x.2.valMinAbs hh hx.2

structure Estimate {α : Type} (p : α ≃ α) (H : α → Prop) (m e : α → ℝ)
    (a b : ℝ) : Prop where
  pos : ∀ x, 0 ≤ e x
  forward : ∀ x, a*m x-b*m (p x) ≤ e x
  reverse : ∀ x, a*m (p x)-b*m x ≤ e x
  outside : ∀ x, H x → a*(m x+m (p x)) ≤ e x

theorem vertical_bound (h : ℤ) (hh : 2 ≤ h) (m e : Grid n → ℝ) (a b : ℝ)
    (hm : ∀ x, 0 ≤ m x) (hb : 0 ≤ b)
    (he : Estimate (vertical h) (farX h) m e a b) :
    ∑ x, (2*pay (vSelect h x) (a*m x) - pay (hCone x) (b*m x) +
      2*pay (farX h x) (a*m x)) ≤ ∑ x, e x := by
  exact account (vertical h) (vSelect h) hCone aligned (farX h) m e a b a hm hb
    (fun x hx => separate x hx.2) (fun _ hx ht => ht hx.1.1) (fun _ => Iff.rfl)
    (fun x hx => (vertical_targets h hh x hx).1)
    (fun x hx => (vertical_targets h hh x hx).2)
    he.pos he.forward he.reverse he.outside

theorem horizontal_bound (h : ℤ) (hh : 2 ≤ h) (m e : Grid n → ℝ) (a b : ℝ)
    (hm : ∀ x, 0 ≤ m x) (hb : 0 ≤ b)
    (he : Estimate (horizontal h) (farY h) m e a b) :
    ∑ x, (2*pay (hSelect h x) (a*m x) - pay (vCone x) (b*m x) +
      2*pay (farY h x) (a*m x)) ≤ ∑ x, e x := by
  exact account (horizontal h) (hSelect h) vCone aligned (farY h) m e a b a hm hb
    (fun x hx ht => separate x ht hx.2) (fun _ hx ht => ht hx.1.2) (fun _ => Iff.rfl)
    (fun x hx => (horizontal_targets h hh x hx).1)
    (fun x hx => (horizontal_targets h hh x hx).2)
    he.pos he.forward he.reverse he.outside

#print axioms alternatives
#print axioms separate
#print axioms vertical_targets
#print axioms horizontal_targets
#print axioms vertical_bound
#print axioms horizontal_bound
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ}

theorem bill (h : ℤ) (m : Grid n → ℝ) (a b : ℝ)
    (hm : ∀ x, 0 ≤ m x) (h0 : m 0=0) (ha : 0 ≤ a) (x : Grid n) :
    (2*a-b)*m x ≤ (2*pay (vSelect h x) (a*m x) - pay (hCone x) (b*m x) +
      2*pay (farX h x) (a*m x)) + (2*pay (hSelect h x) (a*m x) -
      pay (vCone x) (b*m x) + 2*pay (farY h x) (a*m x)) := by
  by_cases hz : x=0
  · simp [pay,hz,h0]
  have hm' := mul_nonneg ha (hm x)
  have split : pay (vSelect h x) (a*m x) + pay (hSelect h x) (a*m x) =
      pay (low h x) (a*m x) ∧
      pay (vCone x) (b*m x) + pay (hCone x) (b*m x) = b*m x := by
    unfold vSelect hSelect
    rcases (alternatives x).2 hz with hv|hh
    · have hh : ¬hCone x := separate x hv
      rw [propext (and_iff_left hv : low h x ∧ vCone x ↔ low h x)]
      simp [pay,hv,hh]
    · have hv : ¬ vCone x := fun h' => separate x h' hh
      rw [propext (and_iff_left hh : low h x ∧ hCone x ↔ low h x)]
      simp [pay,hv,hh]
  have more : a*m x ≤ pay (low h x) (a*m x) + pay (farX h x) (a*m x) +
      pay (farY h x) (a*m x) := by
    by_cases hx : nearZero h x.1 <;> by_cases hy : nearZero h x.2 <;>
      simp [pay,low,farX,farY,hx,hy]
    linarith
  linarith only [split.1,split.2,more]

variable [NeZero n]

theorem combined (h : ℤ) (hh : 2 ≤ h) (m e t : Grid n → ℝ) (a b : ℝ)
    (hm : ∀ x, 0 ≤ m x) (h0 : m 0 = 0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Estimate (vertical h) (farX h) m e a b)
    (ht : Estimate (horizontal h) (farY h) m t a b) :
    (2*a-b)*(∑ x, m x) ≤ (∑ x, e x) + ∑ x, t x := by
  apply le_trans _ (add_le_add (vertical_bound h hh m e a b hm hb he)
    (horizontal_bound h hh m t a b hm hb ht))
  rw [mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun x _ => bill h m a b hm h0 ha x)

noncomputable def weight (f : Grid n → ℂ) (x : Grid n) := ‖f x‖^2

theorem on_fourier (h : ℤ) (hh : 2 ≤ h) (f : Grid n → ℂ) (e t : Grid n → ℝ)
    (a b : ℝ) (hf : ∑ v, f v=0) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (he : Estimate (vertical h) (farX h) (weight (spectrum f)) e a b)
    (ht : Estimate (horizontal h) (farY h) (weight (spectrum f)) t a b) :
    (n:ℝ)^2 * ((2*a-b)*mass f) ≤ (∑ x, e x) + ∑ x, t x := by
  rw [mul_left_comm,←fourier_mass]
  exact combined h hh (weight (spectrum f)) e t a b (fun _ => sq_nonneg _)
    (by simp [weight,missing_constant f hf]) ha hb he ht

#print axioms bill
#print axioms combined
#print axioms on_fourier
end ShearExpansion

namespace ShearExpansion
open Finset

theorem elastic (s t : ℝ) (hs : 0 < s) (ht : s*t=1) (x y : ℝ) :
    (1-s)*x^2 - (t-1)*y^2 ≤ (x-y)^2 := by
  apply le_of_mul_le_mul_left _ hs
  have eq : s*((x-y)^2 - ((1-s)*x^2 - (t-1)*y^2)) = (s*x-y)^2 := by
    linear_combination y^2 * ht
  linarith only [eq,sq_nonneg (s*x-y)]

theorem elastic_complex (s t : ℝ) (hs : 0 < s) (ht : s*t=1) (x y : ℂ) :
    (1-s)*‖x‖^2 - (t-1)*‖y‖^2 ≤ ‖x-y‖^2 := by
  apply le_trans (elastic s t hs ht ‖x‖ ‖y‖)
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le x y) _

theorem elastic_pair (s t : ℝ) (hs : 0 < s) (ht : s*t=1) (x y u : ℂ) (hu : ‖u‖=1) :
    (2*(1-s)*‖x‖^2 - 2*(t-1)*‖y‖^2 ≤ ‖x-y‖^2 + ‖u*x-y‖^2) ∧
    (2*(1-s)*‖y‖^2 - 2*(t-1)*‖x‖^2 ≤ ‖x-y‖^2 + ‖u*x-y‖^2) := by
  have u1 := elastic_complex s t hs ht (u*x) y
  have u2 := elastic_complex s t hs ht y (u*x)
  have v1 := elastic_complex s t hs ht x y
  have v2 := elastic_complex s t hs ht y x
  rw [norm_mul,hu,one_mul] at u1 u2
  rw [norm_sub_rev] at u2 v2
  constructor <;> linarith

theorem complex_sub (x y : ℂ) :
    ‖x-y‖^2 = ‖x‖^2 + ‖y‖^2 - 2*(x*(starRingEnd ℂ) y).re := by
  simp only [Complex.sq_norm,Complex.normSq_sub]

theorem parallelogram (x y : ℂ) :
    ‖x+y‖^2 + ‖x-y‖^2 = 2*(‖x‖^2 + ‖y‖^2) := by
  simp only [Complex.sq_norm,Complex.normSq_sub,Complex.normSq_add]
  ring

theorem paired_lower (x y u : ℂ) (hu : ‖u‖=1) (l : ℝ) (hp : ‖1+u‖ ≤ l) :
    (2-l)*(‖x‖^2+‖y‖^2) ≤ ‖x-y‖^2+‖u*x-y‖^2 := by
  have hl := (norm_nonneg _).trans hp
  have h := Complex.re_le_norm ((1+u)*x*(starRingEnd ℂ) y)
  rw [norm_mul,norm_mul,Complex.norm_conj] at h
  have h1 : ((1+u)*x*(starRingEnd ℂ) y).re ≤ l * ‖x‖ * ‖y‖ :=
    h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hp
      (norm_nonneg _)) (norm_nonneg _))
  rw [add_mul,one_mul,add_mul,Complex.add_re] at h1
  rw [complex_sub,complex_sub,norm_mul,hu,one_mul]
  linarith only [h1,mul_nonneg hl (sq_nonneg (‖x‖-‖y‖))]

theorem short_phase (u : ℂ) (hu : ‖u‖=1) (hd : 1 ≤ ‖u-1‖^2) :
    ‖1+u‖ ≤ Real.sqrt 3 := by
  have h := parallelogram u 1
  rw [hu,norm_one,add_comm u 1] at h
  apply (Real.le_sqrt (norm_nonneg _) (by norm_num)).2
  linarith

#print axioms elastic
#print axioms elastic_complex
#print axioms elastic_pair
#print axioms complex_sub
#print axioms parallelogram
#print axioms paired_lower
#print axioms short_phase
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

noncomputable def phase (z : ZMod n) := ZMod.stdAddChar (-z)
noncomputable def straight (p : Grid n ≃ Grid n) (z : Grid n → ZMod n)
    (F : Grid n → ℂ) (x : Grid n) :=
    ‖F (p x)-F x‖^2 + (‖phase (z x)-1‖^2 / 2) * (weight F x + weight F (p x))
noncomputable def shifted (p : Grid n ≃ Grid n) (z : Grid n → ZMod n)
    (F : Grid n → ℂ) (x : Grid n) :=
    ‖F x-F (p x)‖^2 + ‖phase (z x)*F x-F (p x)‖^2

theorem straight_bound (F : Grid n → ℂ) (p : Grid n ≃ Grid n)
    (z : Grid n → ZMod n) (H : Grid n → Prop)
    (hz : ∀ x, H x → (n:ℤ) ≤ 8 * |(z x).valMinAbs|) :
    Estimate p H (weight F) (straight p z F) (1-Real.sqrt 2/2) (Real.sqrt 2-1) := by
  have h : (Real.sqrt 2/2)*Real.sqrt 2=1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  have uv := elastic_complex (Real.sqrt 2/2) (Real.sqrt 2) (by positivity) h
  have he (x : Grid n) : 0 ≤ (‖phase (z x)-1‖^2 / 2) * (weight F x + weight F (p x)) := by
    unfold weight
    positivity
  constructor
  · intro x
    exact add_nonneg (sq_nonneg _) (he x)
  · intro x
    apply le_add_of_le_of_nonneg _ (he x)
    rw [norm_sub_rev]
    exact uv (F x) (F (p x))
  · intro x
    exact le_add_of_le_of_nonneg (uv (F (p x)) (F x)) (he x)
  · intro x hx
    apply le_add_of_nonneg_of_le (sq_nonneg _)
    apply mul_le_mul_of_nonneg_right _ (add_nonneg (sq_nonneg _) (sq_nonneg _))
    unfold phase
    linarith only [high8 (z x) (hz x hx)]

theorem shifted_bound (F : Grid n → ℂ) (p : Grid n ≃ Grid n)
    (z : Grid n → ZMod n) (H : Grid n → Prop)
    (hz : ∀ x, H x → (n:ℤ) ≤ 6 * |(z x).valMinAbs|) :
    Estimate p H (weight F) (shifted p z F) (2-Real.sqrt 3) (4*Real.sqrt 3/3-2) := by
  have h : (Real.sqrt 3/2)*(2*Real.sqrt 3/3)=1 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]
  have hu (x : Grid n) : ‖phase (z x)‖=1 := unit_phase _
  have hp (x : Grid n) := elastic_pair (Real.sqrt 3/2) (2*Real.sqrt 3/3)
    (by positivity) h (F x) (F (p x)) (phase (z x)) (hu x)
  constructor
  · intro x
    exact add_nonneg (sq_nonneg _) (sq_nonneg _)
  · intro x
    unfold weight shifted
    linarith only [(hp x).1]
  · intro x
    unfold weight shifted
    linarith only [(hp x).2]
  · intro x hx
    exact paired_lower (F x) (F (p x)) (phase (z x)) (hu x) _
       (short_phase _ (hu x) (high6 (z x) (hz x hx)))

theorem slope_three {n : ℕ} (z : ZMod n) (hx : ¬nearZero 3 z) :
    (n:ℤ) ≤ 8 * |z.valMinAbs| := by
  unfold nearZero at hx
  omega

theorem slope_two {n : ℕ} (z : ZMod n) (hx : ¬nearZero 2 z) :
    (n:ℤ) ≤ 6 * |z.valMinAbs| := by
  unfold nearZero at hx
  omega

#print axioms straight_bound
#print axioms shifted_bound
#print axioms slope_three
#print axioms slope_two
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

theorem phase_loss (f : Grid n → ℂ) (p : Grid n ≃ Grid n) (z : Grid n → ZMod n)
    (hp : ∀ a, spectrum (f ∘ p) a = phase (z a) * spectrum f a) :
    (∑ a, ‖phase (z a) - 1‖^2 * weight (spectrum f) a) = (n:ℝ)^2 * move p f := by
  rw [←transform_difference]
  apply sum_congr rfl
  intro a _
  rw [hp,weight,←mul_pow,←norm_mul,sub_mul,one_mul]

theorem distribute_loss (p : Grid n ≃ Grid n) (z : Grid n → ZMod n)
    (F : Grid n → ℂ) (hz : ∀ x, z (p x)=z x) :
    (∑ x,straight p z F x) = move p F + ∑ x, ‖phase (z x)-1‖^2 * weight F x := by
  unfold straight
  rw [sum_add_distrib]
  congr 1
  let g := fun x => ‖phase (z x)-1‖^2 * weight F x
  have t (x) : ‖phase (z x)-1‖^2 / 2 * (weight F x+weight F (p x)) =
      (g x + g (p x))/2 := by
    dsimp [g]
    rw [hz]
    ring
  simp_rw [t]
  rw [←sum_div,sum_add_distrib,Equiv.sum_comp p g]
  change (_ + _)/2 = ∑ x, g x
  ring

theorem total_straight (h : ℤ) (f : Grid n → ℂ) :
    (∑ x,straight (vertical h) Prod.fst (spectrum f) x) +
    (∑ x,straight (horizontal h) Prod.snd (spectrum f) x) =
    (n:ℝ)^2 * (move east f + move north f + move (horizontal h) f +
      move (vertical h) f) := by
  rw [distribute_loss _ _ _ (fun _ => rfl),distribute_loss _ _ _ (fun _ => rfl),
      phase_loss f east Prod.fst (transform_east f),
      phase_loss f north Prod.snd (transform_north f)]
  linarith only [shear_energy h f]

theorem shifted_step (f : Grid n → ℂ) (p t q : Grid n ≃ Grid n)
    (z : Grid n → ZMod n)
    (hp : ∀ g a, spectrum (g ∘ p) a = spectrum g (q.symm a))
    (ht : ∀ a, spectrum (f ∘ t) a = phase (z a) * spectrum f a) :
    (∑ x,shifted q z (spectrum f) x) = (n:ℝ)^2 * (move p f + move (p.trans t) f) := by
  rw [mul_add,←transform_difference,←transform_difference]
  rw [←Equiv.sum_comp q (fun x => ‖spectrum (f ∘ p) x - spectrum f x‖^2),
      ←Equiv.sum_comp q (fun x => ‖spectrum (f ∘ p.trans t) x - spectrum f x‖^2),
      ←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  have eq : f ∘ (p.trans t) = (f ∘ t) ∘ p := rfl
  rw [eq,hp,hp,Equiv.symm_apply_apply,ht]
  rfl

theorem total_shifted (h : ℤ) (f : Grid n → ℂ) :
    (∑ x,shifted (vertical h) Prod.fst (spectrum f) x) +
    (∑ x,shifted (horizontal h) Prod.snd (spectrum f) x) =
    (n:ℝ)^2 * ((move (horizontal h) f + move ((horizontal h).trans east) f) +
      (move (vertical h) f + move ((vertical h).trans north) f)) := by
  have hx (g : Grid n → ℂ) (a : Grid n) : spectrum (g ∘ horizontal h) a =
      spectrum g ((vertical h).symm a) := by
    rw [transform_horizontal,reverse_v]
  have hy (g : Grid n → ℂ) (a : Grid n) : spectrum (g ∘ vertical h) a =
      spectrum g ((horizontal h).symm a) := by
    rw [transform_vertical,reverse_h]
  rw [shifted_step f _ east _ _ hx (transform_east f),
    shifted_step f _ north _ _ hy (transform_north f),←mul_add]

#print axioms phase_loss
#print axioms distribute_loss
#print axioms total_straight
#print axioms shifted_step
#print axioms total_shifted
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

noncomputable def plainEnergy (h : ℤ) (f : Grid n → ℂ) :=
    move east f + move north f + move (horizontal h) f + move (vertical h) f

noncomputable def affineEnergy (h : ℤ) (f : Grid n → ℂ) :=
    (move (horizontal h) f + move ((horizontal h).trans east) f) +
    (move (vertical h) f + move ((vertical h).trans north) f)

theorem three_bound (f : Grid n → ℂ) (hf : ∑ v,f v=0) :
    (3-2*Real.sqrt 2)*mass f ≤ plainEnergy 3 f := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  have hu := Real.sqrt_nonneg (2:ℝ)
  have ha : 0 ≤ 1-Real.sqrt 2/2 := by nlinarith
  have hb : 0 ≤ Real.sqrt 2-1 := by nlinarith
  have he := straight_bound (spectrum f) (vertical 3) Prod.fst (farX 3)
    (fun x hx => slope_three x.1 hx)
  have hh := straight_bound (spectrum f) (horizontal 3) Prod.snd (farY 3)
    (fun x hx => slope_three x.2 hx)
  have sum := on_fourier 3 (by norm_num) f _ _ _ _ hf ha hb he hh
  rw [total_straight,show 2*(1-Real.sqrt 2/2)-(Real.sqrt 2-1) = 3-2*Real.sqrt 2 by ring] at sum
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  exact le_of_mul_le_mul_left sum (pow_pos hn 2)

theorem two_bound (f : Grid n → ℂ) (hf : ∑ v,f v=0) :
    (6-10*Real.sqrt 3/3)*mass f ≤ affineEnergy 2 f := by
  have ht := Real.sq_sqrt (by norm_num : (0:ℝ)≤3)
  have hu := Real.sqrt_nonneg (3:ℝ)
  have ha : 0 ≤ 2-Real.sqrt 3 := by nlinarith
  have hb : 0 ≤ 4*Real.sqrt 3/3-2 := by nlinarith
  have he := shifted_bound (spectrum f) (vertical 2) Prod.fst (farX 2)
    (fun x hx => slope_two x.1 hx)
  have hh := shifted_bound (spectrum f) (horizontal 2) Prod.snd (farY 2)
    (fun x hx => slope_two x.2 hx)
  have sum := on_fourier 2 (by norm_num) f _ _ _ _ hf ha hb he hh
  rw [total_shifted,show 2*(2-Real.sqrt 3)-(4*Real.sqrt 3/3-2) =
    6-10*Real.sqrt 3/3 by ring] at sum
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  exact le_of_mul_le_mul_left sum (pow_pos hn 2)

theorem slack_three : (17157:ℝ)/100000 < 3-2*Real.sqrt 2 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem slack_two : (22649:ℝ)/100000 < 6-10*Real.sqrt 3/3 := by
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤3)]

theorem unit_trial (f : Grid n → ℂ) (hf : ∑ v,f v=0) (h : mass f=1) :
    (1:ℝ)/32 < plainEnergy 3 f := by
  have h' := three_bound f hf
  rw [h,mul_one] at h'
  linarith only [h',slack_three]

#print axioms three_bound
#print axioms two_bound
#print axioms slack_three
#print axioms slack_two
#print axioms unit_trial
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

/-- The standard unit translations followed by the two shears. -/
def fourDirections (h : ℤ) : Fin 4 → Grid n ≃ Grid n :=
  ![east,north,horizontal h,vertical h]

theorem four_moves (h : ℤ) (f : Grid n → ℂ) :
    (∑ i : Fin 4, ∑ x, ‖f (fourDirections h i x) - f x‖^2) = plainEnergy h f := by
  change (∑ i : Fin 4, move (fourDirections h i) f) = _
  simp [Fin.sum_univ_succ,fourDirections,plainEnergy,add_assoc]

theorem expansion_three (f : Grid n → ℂ) (hf : ∑ x, f x = 0)
    (hn : ∑ x, ‖f x‖^2 = 1) :
    (1:ℝ)/32 < ∑ i : Fin 4, ∑ x, ‖f (fourDirections 3 i x)-f x‖^2 := by
  rw [four_moves]
  exact unit_trial f hf hn

/-- Coordinate statement at the sizes k+2 of the first admission. -/
theorem grid_153 (k : ℕ) (u : Grid (k+2) → ℂ) (hu : (∑ x,u x)=0)
    (hn : (∑ x,‖u x‖^2)=1) :
    let steps : Fin 4 → Grid (k+2) → Grid (k+2) :=
      ![fun x => (x.1+1,x.2),fun x => (x.1,x.2+1),
        fun x => (x.1+3*x.2,x.2),fun x => (x.1,x.2+3*x.1)]
    (1:ℝ)/32 < ∑ j : Fin 4, ∑ x, ‖u (steps j x)-u x‖^2 := by
  simpa [Fin.sum_univ_succ,fourDirections,east,north,horizontal,vertical]
    using expansion_three u hu hn

#print axioms four_moves
#print axioms expansion_three
#print axioms grid_153
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix

variable {α : Type} [Fintype α]

theorem dot_sq (v : α → ℝ) : v ⬝ᵥ v = ∑ x, (v x)^2 := by
  simp [dotProduct,pow_two]

theorem dot_nn (v : α → ℝ) : 0 ≤ v ⬝ᵥ v := by
  rw [dot_sq]
  exact sum_nonneg fun _ _ => sq_nonneg _

theorem adjoint_swap (A : Matrix α α ℝ) (hA : Aᵀ=A) (x y : α → ℝ) :
    x ⬝ᵥ A *ᵥ y = A *ᵥ x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hA]

theorem psd_from_form (A : Matrix α α ℝ) (hA : Aᵀ=A)
    (hi : ∀ x, 0 ≤ x ⬝ᵥ A *ᵥ x) : A.PosSemidef := by
  apply Matrix.PosSemidef.of_dotProduct_mulVec_nonneg
  · unfold Matrix.IsHermitian
    ext i j
    simpa using congrArg (fun B : Matrix α α ℝ => B i j) hA
  · intro x
    simpa using hi x

theorem double_bound (A : Matrix α α ℝ) (hA : Aᵀ=A) (c : ℝ) (hc : 0<c)
    (fixed : ∀ v, (∑ x,v x)=0 → (∑ x,(A *ᵥ v) x)=0)
    (upper : ∀ v, (∑ x,v x)=0 → v ⬝ᵥ A *ᵥ v ≤ c*(v ⬝ᵥ v))
    (lower : ∀ v, (∑ x,v x)=0 → -c*(v ⬝ᵥ v) ≤ v ⬝ᵥ A *ᵥ v)
    (v : α → ℝ) (hv : ∑ x,v x=0) :
    A *ᵥ v ⬝ᵥ A *ᵥ v ≤ c^2*(v ⬝ᵥ v) := by
  have hp : (∑ x,(c • v + A *ᵥ v) x)=0 := by
    simp [Pi.add_apply,sum_add_distrib,←mul_sum,hv,fixed v hv]
  have hn : (∑ x,(c • v - A *ᵥ v) x)=0 := by
    simp [Pi.sub_apply,sum_sub_distrib,←mul_sum,hv,fixed v hv]
  have plus := upper _ hp
  have minus := lower _ hn
  simp only [mulVec_add,mulVec_sub,mulVec_smul,add_dotProduct,sub_dotProduct,
    dotProduct_add,dotProduct_sub,smul_dotProduct,dotProduct_smul,smul_eq_mul,
    adjoint_swap A hA v (A *ᵥ v)] at plus minus
  apply le_of_mul_le_mul_left _ hc
  linarith only [plus,minus]

theorem positive_bound (A : Matrix α α ℝ) (hA : Aᵀ=A) (c : ℝ) (hc : 0<c)
    (fixed : ∀ v, (∑ x,v x)=0 → (∑ x,(A *ᵥ v) x)=0)
    (upper : ∀ v, (∑ x,v x)=0 → v ⬝ᵥ A *ᵥ v ≤ c*(v ⬝ᵥ v))
    (pos : ∀ v, 0 ≤ v ⬝ᵥ A *ᵥ v)
    (v : α → ℝ) (hv : ∑ x,v x=0) :
    A *ᵥ v ⬝ᵥ A *ᵥ v ≤ c^2*(v ⬝ᵥ v) :=
  double_bound A hA c hc fixed upper
    (fun w _ => le_trans (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hc.le)
      (dot_nn w)) (pos w)) v hv

#print axioms dot_sq
#print axioms dot_nn
#print axioms adjoint_swap
#print axioms psd_from_form
#print axioms double_bound
#print axioms positive_bound
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [DecidableEq α]

noncomputable def entry (x y : α) : ℝ := if x=y then 1 else 0
noncomputable def twoWays (p : α ≃ α) (x y : α) := entry (p x) y + entry (p.symm x) y
noncomputable def transition (G : Fin 4 → α ≃ α) (l d : ℝ) : Matrix α α ℝ :=
  Matrix.of fun x y => ((∑ i, twoWays (G i) x y) + l*entry x y) / d

theorem entry_comm (x y : α) : entry x y = entry y x := by
  simp [entry,eq_comm]

theorem both_ways (p : α ≃ α) (x y : α) : twoWays p x y = twoWays p y x := by
  unfold twoWays
  rw [add_comm]
  congr 1
  · simp only [entry,Equiv.symm_apply_eq]
    simp [eq_comm]
  · simp only [entry,Equiv.symm_apply_eq]
    simp [eq_comm]

theorem symmetric (G : Fin 4 → α ≃ α) (l d : ℝ) :
    (transition G l d)ᵀ = transition G l d := by
  ext x y
  simp only [Matrix.transpose_apply,transition,Matrix.of_apply]
  rw [entry_comm y x]
  simp_rw [both_ways _ y x]

variable [Fintype α]

theorem one_step (x : α) (f : α → ℝ) : ∑ y,entry x y * f y = f x := by
  simp [entry]

theorem two_steps (p : α ≃ α) (x : α) (f : α → ℝ) :
    ∑ y, twoWays p x y * f y = f (p x)+f (p.symm x) := by
  simp only [twoWays,add_mul,sum_add_distrib,one_step]

theorem row_formula (G : Fin 4 → α ≃ α) (l d : ℝ) (f : α → ℝ) (x : α) :
    (transition G l d *ᵥ f) x =
    ((∑ i, (f (G i x)+f ((G i).symm x))) + l*f x) / d := by
  change (∑ y, ((∑ i, twoWays (G i) x y) + l*entry x y) / d * f y) = _
  simp only [div_mul_eq_mul_div,←sum_div,add_mul,sum_mul,sum_add_distrib,
      mul_assoc,←mul_sum,one_step]
  rw [sum_comm]
  simp_rw [two_steps,sum_add_distrib]

theorem preserved (G : Fin 4 → α ≃ α) (l d : ℝ) (v : α → ℝ) (hv : ∑ x,v x=0) :
    ∑ x,(transition G l d *ᵥ v) x=0 := by
  simp only [row_formula,←sum_div,sum_add_distrib,←mul_sum,hv]
  rw [sum_comm,sum_comm (f:=fun x i => v ((G i).symm x))]
  simp [Equiv.sum_comp,hv]

#print axioms entry_comm
#print axioms both_ways
#print axioms symmetric
#print axioms one_step
#print axioms two_steps
#print axioms row_formula
#print axioms preserved
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α]

noncomputable def jump (p : α ≃ α) (v : α → ℝ) := ∑ x, (v (p x)-v x)^2
noncomputable def flip (p : α ≃ α) (v : α → ℝ) := ∑ x, (v (p x)+v x)^2
noncomputable def pairedForm (p : α ≃ α) (v : α → ℝ) :=
  ∑ x,v x*(v (p x)+v (p.symm x))

theorem jump_nn (p : α ≃ α) (v : α → ℝ) : 0 ≤ jump p v :=
  sum_nonneg fun _ _ => sq_nonneg _
theorem flip_nn (p : α ≃ α) (v : α → ℝ) : 0 ≤ flip p v :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem inverse_product (p : α ≃ α) (v : α → ℝ) :
    (∑ x,v x*v (p.symm x)) = ∑ x,v x*v (p x) := by
  rw [←Equiv.sum_comp p (fun x => v x*v (p.symm x))]
  simp [mul_comm]

theorem paired_value (p : α ≃ α) (v : α → ℝ) :
    pairedForm p v = 2*(∑ x,v x*v (p x)) := by
  unfold pairedForm
  simp_rw [mul_add]
  rw [sum_add_distrib,inverse_product]
  ring

theorem jump_value (p : α ≃ α) (v : α → ℝ) :
    jump p v = 2*(v ⬝ᵥ v) - pairedForm p v := by
  unfold jump
  rw [dot_sq,paired_value]
  have e (x) : (v (p x)-v x)^2 = (v (p x))^2 + (v x)^2 - 2*(v x*v (p x)) := by ring
  simp_rw [e]
  rw [sum_sub_distrib,sum_add_distrib,←mul_sum,Equiv.sum_comp p (fun x => (v x)^2)]
  ring

theorem flip_value (p : α ≃ α) (v : α → ℝ) :
    flip p v = 2*(v ⬝ᵥ v) + pairedForm p v := by
  unfold flip
  rw [dot_sq,paired_value]
  have e (x) : (v (p x)+v x)^2 = (v (p x))^2 + (v x)^2 + 2*(v x*v (p x)) := by ring
  simp_rw [e]
  rw [sum_add_distrib,sum_add_distrib,←mul_sum,Equiv.sum_comp p (fun x => (v x)^2)]
  ring

theorem four_jumps (G : Fin 4 → α ≃ α) (v : α → ℝ) :
    (∑ i,jump (G i) v) = 8*(v ⬝ᵥ v) - ∑ i,pairedForm (G i) v := by
  simp [jump_value,sum_sub_distrib]
  ring

theorem four_flips (G : Fin 4 → α ≃ α) (v : α → ℝ) :
    (∑ i,flip (G i) v) = 8*(v ⬝ᵥ v) + ∑ i,pairedForm (G i) v := by
  simp [flip_value,sum_add_distrib]
  ring

variable [DecidableEq α]

theorem form_formula (G : Fin 4 → α ≃ α) (l d : ℝ) (v : α → ℝ) :
    v ⬝ᵥ transition G l d *ᵥ v =
      ((∑ i,pairedForm (G i) v)+l*(v ⬝ᵥ v))/d := by
  unfold dotProduct
  simp only [row_formula,←mul_div_assoc,mul_add,mul_sum,←sum_div,sum_add_distrib]
  have hl (x) : v x * (l * v x) = l * (v x * v x) := by ring
  simp_rw [hl,←mul_sum]
  unfold pairedForm
  simp only [mul_add,sum_add_distrib,mul_sum]
  rw [sum_comm (f:=fun x i => v x*v (G i x)),sum_comm (f:=fun x i => v x*v ((G i).symm x))]

theorem lazy_formula (G : Fin 4 → α ≃ α) (v : α → ℝ) :
    v ⬝ᵥ transition G 8 16 *ᵥ v =
       v ⬝ᵥ v - (∑ i, jump (G i) v)/16 := by
  rw [form_formula,four_jumps]
  ring

theorem lazy_positive (G : Fin 4 → α ≃ α) (v : α → ℝ) :
    0 ≤ v ⬝ᵥ transition G 8 16 *ᵥ v := by
  have h : 0 ≤ ∑ i, flip (G i) v := sum_nonneg fun _ _ => flip_nn _ _
  rw [four_flips] at h
  rw [form_formula]
  linarith

#print axioms jump_nn
#print axioms flip_nn
#print axioms inverse_product
#print axioms paired_value
#print axioms jump_value
#print axioms flip_value
#print axioms four_jumps
#print axioms four_flips
#print axioms form_formula
#print axioms lazy_formula
#print axioms lazy_positive
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {n : ℕ} [NeZero n]

noncomputable def embed (f : Grid n → ℝ) : Grid n → ℂ := fun x => (f x:ℂ)

theorem mass_real (f : Grid n → ℝ) : mass (embed f) = f ⬝ᵥ f := by
  rw [dot_sq]
  simp [mass,embed,Complex.norm_real,Real.norm_eq_abs,sq_abs]

theorem move_real (p : Grid n ≃ Grid n) (f : Grid n → ℝ) :
    move p (embed f) = jump p f := by
  simp only [move,embed,←Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,sq_abs,jump]

theorem embed_zero (f : Grid n → ℝ) (hf : ∑ x,f x=0) :
    ∑ x,embed f x=0 := by
  simp [embed,←Complex.ofReal_sum,hf]

def affineFour (j : ℤ) : Fin 4 → Grid n ≃ Grid n :=
  ![horizontal j,(horizontal j).trans east,vertical j,(vertical j).trans north]

theorem affine_sum (j : ℤ) (f : Grid n → ℝ) :
    (∑ i,jump (affineFour j i) f) = affineEnergy j (embed f) := by
  rw [Fin.sum_univ_four]
  simp [affineEnergy,move_real,affineFour,add_assoc]

noncomputable def affineWalk (n : ℕ) [NeZero n] : Matrix (Grid n) (Grid n) ℝ :=
   transition (affineFour 2) 8 16

noncomputable def lazyRate : ℝ := 1-(6-10*Real.sqrt 3/3)/16

theorem lazy_rate_pos : 0 < lazyRate := by
  unfold lazyRate
  linarith [Real.sqrt_nonneg 3]

theorem lazy_rate_slack : lazyRate < (985845:ℝ)/1000000 := by
  unfold lazyRate
  linarith only [slack_two]

theorem affine_upper (f : Grid n → ℝ) (hf : ∑ x,f x=0) :
    f ⬝ᵥ affineWalk n *ᵥ f ≤ lazyRate * (f ⬝ᵥ f) := by
  have he := two_bound (embed f) (embed_zero f hf)
  rw [mass_real] at he
  unfold affineWalk lazyRate
  rw [lazy_formula,affine_sum]
  linarith only [he]

theorem affine_symmetric (n : ℕ) [NeZero n] : (affineWalk n)ᵀ=affineWalk n :=
   symmetric _ _ _

theorem affine_psd (n : ℕ) [NeZero n] : (affineWalk n).PosSemidef :=
   psd_from_form _ (affine_symmetric n) (lazy_positive _)

theorem affine_sharp (f : Grid n → ℝ) (hf : ∑ x, f x=0) :
    affineWalk n *ᵥ f ⬝ᵥ affineWalk n *ᵥ f ≤ lazyRate^2*(f ⬝ᵥ f) :=
  positive_bound _ (affine_symmetric n) _ lazy_rate_pos
    (preserved _ _ _) affine_upper (lazy_positive _) f hf

theorem affine_goal (f : Grid n → ℝ) (hf : ∑ x, f x=0) :
    affineWalk n *ᵥ f ⬝ᵥ affineWalk n *ᵥ f ≤ ((4095:ℝ)/4096)^2*(f ⬝ᵥ f) := by
  apply (affine_sharp f hf).trans
  apply mul_le_mul_of_nonneg_right _ (dot_nn f)
  exact pow_le_pow_left₀ lazy_rate_pos.le (by linarith [lazy_rate_slack]) 2

#print axioms mass_real
#print axioms move_real
#print axioms embed_zero
#print axioms affine_sum
#print axioms lazy_rate_pos
#print axioms lazy_rate_slack
#print axioms affine_upper
#print axioms affine_symmetric
#print axioms affine_psd
#print axioms affine_sharp
#print axioms affine_goal
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix

variable {n : ℕ} [NeZero n]

/-- Four affine maps, their inverses and eight copies of the identity. -/
def choice (i : Fin 16) (x : Grid n) : Grid n :=
  if i.val=0 then (x.1+2*x.2,x.2)
  else if i.val=1 then (x.1+2*x.2+1,x.2)
  else if i.val=2 then (x.1,x.2+2*x.1)
  else if i.val=3 then (x.1,x.2+2*x.1+1)
  else if i.val=4 then (x.1-2*x.2,x.2)
  else if i.val=5 then (x.1-2*x.2-1,x.2)
  else if i.val=6 then (x.1,x.2-2*x.1)
  else if i.val=7 then (x.1,x.2-2*x.1-1)
  else x

noncomputable def recorded (n : ℕ) [NeZero n] : Matrix (Grid n) (Grid n) ℝ :=
  Matrix.of fun x y => (1/16:ℝ) * ∑ j : Fin 16, if choice j x = y then (1:ℝ) else 0

theorem list_matches (n : ℕ) [NeZero n] : recorded n = affineWalk n := by
  ext x y
  have subOrder (t u : ZMod n) : t-1-u=t-u-1 := by ring
  simp only [recorded,affineWalk,transition,Matrix.of_apply,Fin.sum_univ_succ]
  by_cases hz : x=y <;>
    simp [choice,twoWays,entry,affineFour,vertical,horizontal,north,east,subOrder,hz] <;>
    ring

theorem grid_177 (k : ℕ) :
    let A := recorded (k+1)
    Aᵀ=A ∧ A.PosSemidef ∧ ∀ v : Grid (k+1) → ℝ, (∑ x,v x)=0 →
      A *ᵥ v ⬝ᵥ A *ᵥ v ≤ ((4095:ℝ)/4096)^2 * (v ⬝ᵥ v) := by
  dsimp only
  rw [list_matches]
  exact ⟨affine_symmetric _,affine_psd _,affine_goal⟩

#print axioms list_matches
#print axioms grid_177
end ShearExpansion

namespace ShearExpansion
open Finset

theorem seven (a b c d e f g : ℝ) :
    4*a^2 ≤ 17 * (((a+b)^2 + (b+c)^2 + (c+d)^2 + (d+e)^2)/2 +
        ((e+f)^2 + (f+g)^2 + (g+a)^2)/3) := by
  linarith only [sq_nonneg (17*(a+b)-4*a),sq_nonneg (17*(b+c)+4*a),
    sq_nonneg (17*(c+d)-4*a),sq_nonneg (17*(d+e)+4*a),
    sq_nonneg (17*(e+f)-6*a),sq_nonneg (17*(f+g)+6*a),sq_nonneg (17*(g+a)-6*a)]

variable {α : Type} [Fintype α]

theorem flip_inverse (p : α ≃ α) (v : α → ℝ) :
    flip p.symm v = flip p v := by
  unfold flip
  rw [←Equiv.sum_comp p (fun x => (v (p.symm x) + v x)^2)]
  simp [add_comm]

theorem odd_relation (p q r : α ≃ α) (v : α → ℝ)
    (rel : ∀ x, r (r (r (q (p (q.symm (p.symm x))))))=x) :
    4*(v ⬝ᵥ v) ≤ 17*(flip p v + flip q v + flip r v) := by
  let b := p.symm
  let c := b.trans q.symm
  let d := c.trans p
  let e := d.trans q
  let f := e.trans r
  let g := f.trans r
  have step (u s : α ≃ α) :
      (∑ x, (v (u x)+v (s (u x)))^2) = flip s v := by
    unfold flip
    rw [←Equiv.sum_comp u (fun y => (v (s y)+v y)^2)]
    simp [add_comm]
  have last : (∑ x,(v (g x)+v x)^2) = flip r v := by
    have eq (x : α) : r (g x)=x := rel x
    simpa only [eq] using step g r
  have h := sum_le_sum (s := (univ : Finset α)) (fun x _ =>
     seven (v x) (v (b x)) (v (c x)) (v (d x)) (v (e x)) (v (f x)) (v (g x)))
  have first : (∑ x,(v x+v (b x))^2) = flip p v := by
    rw [←flip_inverse p]
    simp [flip,b,add_comm]
  simp only [←mul_sum,←sum_div,sum_add_distrib] at h
  rw [first,last] at h
  have bc : (∑ x,(v (b x)+v (c x))^2) = flip q.symm v := step b q.symm
  have cd : (∑ x,(v (c x)+v (d x))^2) = flip p v := step c p
  have de : (∑ x,(v (d x)+v (e x))^2) = flip q v := step d q
  have ef : (∑ x,(v (e x)+v (f x))^2) = flip r v := step e r
  have fg : (∑ x,(v (f x)+v (g x))^2) = flip r v := step f r
  rw [bc,cd,de,ef,fg,flip_inverse q] at h
  rw [dot_sq]
  linarith only [h]

variable {n : ℕ} [NeZero n]

omit [NeZero n] in
theorem grid_identity (x : Grid n) :
    east.symm (east.symm (east.symm (horizontal 3 (north ((horizontal 3).symm
        (north.symm x))))))=x := by
  ext <;> simp [east,north,horizontal]
  ring

theorem three_negative (v : Grid n → ℝ) :
    (4:ℝ)/17*(v ⬝ᵥ v) ≤ ∑ i, flip (fourDirections 3 i) v := by
  have h := odd_relation north (horizontal 3) east.symm v grid_identity
  rw [flip_inverse] at h
  rw [Fin.sum_univ_four]
  change _ ≤ flip east v + flip north v + flip (horizontal 3) v + flip (vertical 3) v
  linarith only [h,flip_nn (vertical 3) v]

#print axioms seven
#print axioms flip_inverse
#print axioms odd_relation
#print axioms grid_identity
#print axioms three_negative
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {n : ℕ} [NeZero n]

noncomputable def plainWalk (n : ℕ) [NeZero n] : Matrix (Grid n) (Grid n) ℝ :=
  transition (fourDirections 3) 0 8
noncomputable def plainRate : ℝ := (5+2*Real.sqrt 2)/8

theorem plain_slack : plainRate < (15657:ℝ)/16000 := by
  unfold plainRate
  nlinarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem plain_lower : (1:ℝ)-1/34 ≤ plainRate := by
  unfold plainRate
  nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2),Real.sqrt_nonneg 2]

theorem plain_symmetric (n : ℕ) [NeZero n] : (plainWalk n)ᵀ=plainWalk n :=
  symmetric _ _ _

theorem plain_sum (j : ℤ) (f : Grid n → ℝ) :
    (∑ i,jump (fourDirections j i) f) = plainEnergy j (embed f) := by
  rw [Fin.sum_univ_four]
  simp [plainEnergy,move_real,fourDirections]

theorem raw_mean (v : Grid n → ℝ) (hv : ∑ x,v x=0) :
    v ⬝ᵥ plainWalk n *ᵥ v ≤ plainRate*(v ⬝ᵥ v) := by
  have h := three_bound _ (embed_zero v hv)
  rw [mass_real,←plain_sum,four_jumps] at h
  unfold plainWalk plainRate
  rw [form_formula]
  linarith only [h]

theorem raw_floor (v : Grid n → ℝ) :
    -plainRate*(v ⬝ᵥ v) ≤ v ⬝ᵥ plainWalk n *ᵥ v := by
  have h := three_negative v
  rw [four_flips] at h
  unfold plainWalk
  rw [form_formula]
  linarith only [h,mul_le_mul_of_nonneg_right plain_lower (dot_nn v)]

theorem raw_contraction (f : Grid n → ℝ) (hf : ∑ x, f x=0) :
    plainWalk n *ᵥ f ⬝ᵥ plainWalk n *ᵥ f ≤ plainRate^2*(f ⬝ᵥ f) :=
  double_bound _ (plain_symmetric n) _ (by linarith [plain_lower])
    (preserved _ _ _) raw_mean (fun v _ => raw_floor v) f hf

#print axioms plain_slack
#print axioms plain_lower
#print axioms plain_symmetric
#print axioms plain_sum
#print axioms raw_mean
#print axioms raw_floor
#print axioms raw_contraction
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ}

def rad (x : ZMod n) := |x.valMinAbs|
def foldDist (m u : ℤ) := min |u| (abs (m-|u|))
def toll (a b : ℤ) : ℤ := if a<b then 2 else if b<a then 4 else 3

def channel (x y : ZMod n) := toll (rad y) (rad (y+2*x)) + toll (rad y) (rad (y-2*x))

theorem rad_nn (x : ZMod n) : 0 ≤ rad x := abs_nonneg _
theorem rad_zero (x : ZMod n) : rad x = 0 ↔ x=0 := by
  simp [rad]

theorem rad_neg (x : ZMod n) : rad (-x)=rad x :=
  ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr (.inr rfl)

theorem toll_bounds (x y : ℤ) : 2 ≤ toll x y ∧ toll x y ≤ 4 := by
  unfold toll
  split_ifs <;> omega

theorem channel_bounds (x y : ZMod n) : 4 ≤ channel x y ∧ channel x y ≤ 8 := by
  unfold channel
  have ha := toll_bounds (rad y) (rad (y+2*x))
  have hb := toll_bounds (rad y) (rad (y-2*x))
  omega

theorem channel_first (x y : ZMod n) : channel (-x) y = channel x y := by
  simp [channel,sub_eq_add_neg,add_comm]

theorem channel_second (x y : ZMod n) : channel x (-y) = channel x y := by
  have h1 : -y+2*x = -(y-2*x) := by ring
  have h2 : -y-2*x = -(y+2*x) := by ring
  simp only [channel,h1,h2,rad_neg]
  exact add_comm _ _

theorem flip_to_rad (x : ZMod n) : (rad x : ZMod n)=x ∨ (rad x : ZMod n) = -x := by
  unfold rad
  rcases le_total 0 x.valMinAbs with h|h
  · left
    rw [abs_of_nonneg h,ZMod.coe_valMinAbs]
  · right
    rw [abs_of_nonpos h,Int.cast_neg,ZMod.coe_valMinAbs]

theorem channel_abs (x y : ZMod n) :
    channel (rad x : ZMod n) (rad y : ZMod n) = channel x y := by
  rcases flip_to_rad x with h|h <;> rcases flip_to_rad y with g|g <;>
    simp [h,g,channel_first,channel_second]

variable [NeZero n]

theorem rad_max (x : ZMod n) : 2*rad x ≤ (n:ℤ) := by
  have h := ZMod.valMinAbs_mem_Ioc x
  rw [Set.mem_Ioc] at h
  unfold rad
  rw [abs_eq_max_neg]
  omega

theorem rad_small (u : ℤ) (h : 2*|u| ≤ (n:ℤ)) : rad (u : ZMod n) = |u| := by
  have hn := NeZero.pos n
  have q : ((|u| : ℤ) : ZMod n).valMinAbs = |u| := by
    rw [ZMod.valMinAbs_spec,Set.mem_Ioc]
    have := abs_nonneg u
    exact ⟨rfl,by omega⟩
  have t : rad (u : ZMod n) = rad ((|u|:ℤ):ZMod n) := by
    apply ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr
    rcases le_total 0 u with h0|h0
    · left
      rw [abs_of_nonneg h0]
    · right
      rw [abs_of_nonpos h0,Int.cast_neg,neg_neg]
  rw [t,rad,q,abs_abs]

theorem rad_fold (u : ℤ) (h : 2*|u| ≤ 3*(n:ℤ)) :
    rad (u : ZMod n) = foldDist n u := by
  unfold foldDist
  by_cases c : 2*|u| ≤ (n:ℤ)
  · rw [rad_small u c]
    have h1 := abs_nonneg u
    rw [abs_of_nonneg (by omega : 0 ≤ (n:ℤ)-|u|)]
    omega
  have he : rad (u : ZMod n) = rad (((n:ℤ)-|u| : ℤ):ZMod n) := by
    apply ZMod.abs_valMinAbs_eq_abs_valMinAbs.mpr
    rcases le_total 0 u with h0|h0
    · right
      simp [abs_of_nonneg h0]
    · left
      simp [abs_of_nonpos h0]
  have eq : abs ((n:ℤ)-|u|) = max ((n:ℤ)-|u|) (-((n:ℤ)-|u|)) := abs_eq_max_neg
  have hb : 2*(abs ((n:ℤ)-|u|)) ≤ (n:ℤ) := by
    rw [eq]
    omega
  rw [he,rad_small _ hb,eq]
  omega

#print axioms rad_nn
#print axioms rad_zero
#print axioms rad_neg
#print axioms toll_bounds
#print axioms channel_bounds
#print axioms channel_first
#print axioms channel_second
#print axioms flip_to_rad
#print axioms channel_abs
#print axioms rad_max
#print axioms rad_small
#print axioms rad_fold
end ShearExpansion

namespace ShearExpansion
open Finset

def bothCosts (m x y : ℤ) : ℤ :=
  if x=0 ∨ 2*x=m then 6 else toll (2*(x+y)) m + toll y x

theorem outward (m x y : ℤ) (hx : 0<x) (hx' : 2*x<m) (hy : 0≤y) (hy' : 2*y≤m) :
    toll y (foldDist m (y+2*x)) = toll (2*(x+y)) m := by
  unfold toll foldDist
  simp only [abs_eq_max_neg]
  split_ifs <;> omega

theorem inward (m x y : ℤ) (hx : 0<x) (hx' : 2*x<m) (hy : 0≤y) (hy' : 2*y≤m) :
    toll y (foldDist m (y-2*x)) = toll y x := by
  unfold toll foldDist
  simp only [abs_eq_max_neg]
  split_ifs <;> omega

theorem costs_formula (m x y : ℤ) (hx : 0≤x) (hx' : 2*x≤m) (hy : 0≤y) (hy' : 2*y≤m) :
    toll y (foldDist m (y+2*x)) + toll y (foldDist m (y-2*x)) = bothCosts m x y := by
  unfold bothCosts
  split
  · rename_i h
    have ha : foldDist m (y+2*x) = y := by
      simp only [foldDist,abs_eq_max_neg]
      omega
    have hb : foldDist m (y-2*x) = y := by
      simp only [foldDist,abs_eq_max_neg]
      omega
    simp [ha,hb,toll]
  · have hx0 : 0<x := by omega
    have hx1 : 2*x<m := by omega
    rw [outward m x y hx0 hx1 hy hy',inward m x y hx0 hx1 hy hy']

theorem diamond_inside (m x y : ℤ) (hx : 0≤x) (hy : 0≤y) (hz : x≠0 ∨ y≠0)
    (hd : 2*(x+y)<m) : bothCosts m x y + bothCosts m y x ≤ 10 := by
  unfold bothCosts toll
  split_ifs <;> omega

theorem diamond_everywhere (m x y : ℤ) :
    bothCosts m x y + bothCosts m y x ≤ 14 := by
  unfold bothCosts toll
  split_ifs <;> omega

variable {n : ℕ} [NeZero n]

theorem channel_eq (x y : ZMod n) : channel x y = bothCosts n (rad x) (rad y) := by
  have hx := rad_nn x
  have hy := rad_nn y
  have hu := rad_max x
  have hv := rad_max y
  have e1 := rad_fold (n:=n) (rad y+2*rad x) (by rw [abs_eq_max_neg];omega)
  have e2 := rad_fold (n:=n) (rad y-2*rad x) (by rw [abs_eq_max_neg];omega)
  have e3 := rad_small (n:=n) (rad y) (by rw [abs_of_nonneg hy]; exact hv)
  push_cast at e1 e2
  rw [←channel_abs x y,channel,e1,e2,e3,abs_of_nonneg hy]
  exact costs_formula _ _ _ hx hu hy hv

#print axioms outward
#print axioms inward
#print axioms costs_formula
#print axioms diamond_inside
#print axioms diamond_everywhere
#print axioms channel_eq
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

noncomputable def coeff (x : ZMod n) := ‖1+phase x‖/2

theorem coeff_nonneg (x : ZMod n) : 0 ≤ coeff x := by
  unfold coeff
  positivity
theorem coeff_max (x : ZMod n) : coeff x ≤ 1 := by
  have h := norm_add_le (1:ℂ) (phase x)
  rw [norm_one,show ‖phase x‖=1 from unit_phase _] at h
  unfold coeff
  linarith only [h]

theorem coeff_cosine (x : ZMod n) :
    2 * coeff x ^ 2 = 1 + Real.cos |ang x| := by
  have h := parallelogram (phase x) 1
  rw [show ‖phase x‖=1 from unit_phase _,norm_one,add_comm (phase x) 1] at h
  unfold coeff phase
  unfold phase at h
  rw [phase_distance] at h
  rw [Real.cos_abs]
  linarith only [h]

theorem angled (x y : ZMod n) (hd : (n:ℤ) ≤ 2*(rad x+rad y)) :
    Real.pi ≤ |ang x|+|ang y| := by
  have hn : (0:ℝ) < n := by exact_mod_cast NeZero.pos n
  have h : (n:ℝ) ≤ 2*(|(x.valMinAbs:ℝ)|+|(y.valMinAbs:ℝ)|) := by
    unfold rad at hd
    exact_mod_cast hd
  unfold ang
  rw [abs_div,abs_div,abs_mul,abs_mul (2*Real.pi) (y.valMinAbs:ℝ),
    abs_of_pos hn,abs_of_pos (by positivity : 0 < 2*Real.pi),←add_div,le_div_iff₀ hn]
  nlinarith [mul_le_mul_of_nonneg_left h Real.pi_pos.le]

theorem outer_circle (x y : ZMod n) (hd : (n:ℤ) ≤ 2*(rad x+rad y)) :
    coeff x ^ 2 + coeff y ^ 2 ≤ 1 := by
  have ht : Real.pi-|ang y| ≤ |ang x| := by linarith only [angled x y hd]
  have h := Real.cos_le_cos_of_nonneg_of_le_pi
    (sub_nonneg.mpr (angle_bound y)) (angle_bound x) ht
  rw [Real.cos_pi_sub] at h
  linarith only [h,coeff_cosine x,coeff_cosine y]

theorem cost_squares (v w : ℤ) (hv : 4≤v ∧ v≤8) (hw : 4≤w ∧ w≤8) (ht : v+w≤14) :
    (v:ℝ)^2+(w:ℝ)^2 ≤ 100 := by
  obtain ⟨hv1,hv2⟩ := hv
  obtain ⟨hw1,hw2⟩ := hw
  interval_cases v <;> interval_cases w <;> norm_num at *

theorem scalar_cost (c d V H : ℝ) (hp : c^2+d^2≤1) (ht : V^2+H^2≤100) :
    c*V + d*H ≤ 10 := by
  have h := mul_le_mul_of_nonneg_right hp (add_nonneg (sq_nonneg V) (sq_nonneg H))
  have e : (c*V + d*H)^2 ≤ 100 := by
    nlinarith only [ht,h,sq_nonneg (c*H-d*V)]
  nlinarith only [e]

theorem diamond (x y : ZMod n) (h0 : x≠0 ∨ y≠0) :
    coeff x * (channel x y:ℝ) + coeff y * (channel y x:ℝ) ≤ 10 := by
  have hv := channel_bounds x y
  have hw := channel_bounds y x
  by_cases hd : 2*(rad x+rad y) < (n:ℤ)
  · have h : channel x y + channel y x ≤ 10 := by
      rw [channel_eq,channel_eq]
      exact diamond_inside _ _ _ (rad_nn x) (rad_nn y) (by simpa only [ne_eq,rad_zero] using h0) hd
    have h1 : 0≤ (channel x y:ℝ) := by exact_mod_cast (show 0≤channel x y by omega)
    have h2 : 0≤ (channel y x:ℝ) := by exact_mod_cast (show 0≤channel y x by omega)
    have hr : (channel x y:ℝ) + (channel y x:ℝ) ≤ 10 := by exact_mod_cast h
    linarith only [hr,mul_le_mul_of_nonneg_right (coeff_max x) h1,
      mul_le_mul_of_nonneg_right (coeff_max y) h2]
  · apply scalar_cost _ _ _ _ (outer_circle x y (le_of_not_gt hd))
    apply cost_squares _ _ hv hw
    rw [channel_eq,channel_eq]
    exact diamond_everywhere _ _ _

#print axioms coeff_nonneg
#print axioms coeff_max
#print axioms coeff_cosine
#print axioms angled
#print axioms outer_circle
#print axioms cost_squares
#print axioms scalar_cost
#print axioms diamond
end ShearExpansion

namespace ShearExpansion
open Finset

theorem balanced_cost (x y : ℝ) :
    4*Real.sqrt 2*x*y ≤ 2*x^2+4*y^2 := by
  have h := Real.sq_sqrt (by norm_num : (0:ℝ)≤2)
  linarith only [sq_nonneg (Real.sqrt 2*x-2*y),congrArg (fun z : ℝ => z*x^2) h]

theorem cost_bound (a b : ℤ) (x y : ℝ) :
    4*Real.sqrt 2*x*y ≤ (toll a b:ℝ)*x^2 + (toll b a:ℝ)*y^2 := by
  unfold toll
  split_ifs <;> first | omega | (norm_num; linarith only [balanced_cost x y,balanced_cost y x])

variable {n : ℕ} [NeZero n]

theorem shifted_identity (x y u : ℂ) (hu : ‖u‖=1) :
    2*(‖x‖^2+‖y‖^2) - (‖x-y‖^2+‖u*x-y‖^2) =
      2*((1+u)*x*(starRingEnd ℂ) y).re := by
  rw [complex_sub,complex_sub,norm_mul,hu,one_mul,add_mul (1:ℂ) u,one_mul,add_mul,Complex.add_re]
  ring

theorem cross_bound (x y : ℂ) (z : ZMod n) (a b : ℤ) :
    Real.sqrt 2 * |2*(‖x‖^2+‖y‖^2) - (‖x-y‖^2+‖phase z*x-y‖^2)| ≤
       coeff z * ((toll a b:ℝ)*‖x‖^2 + (toll b a:ℝ)*‖y‖^2) := by
  rw [shifted_identity x y (phase z) (unit_phase (-z)),abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (cost_bound a b ‖x‖ ‖y‖) (coeff_nonneg z))
  have h := Complex.abs_re_le_norm ((1+phase z)*x*(starRingEnd ℂ) y)
  rw [norm_mul,norm_mul,Complex.norm_conj] at h
  unfold coeff
  linarith only [mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg 2)]

noncomputable def correlation (p : Grid n ≃ Grid n) (z : Grid n → ZMod n)
    (F : Grid n → ℂ) (x : Grid n) :=
    2*(weight F x+weight F (p x)) - shifted p z F x

theorem cross_sum (p : Grid n ≃ Grid n) (z : Grid n → ZMod n) (F : Grid n → ℂ) :
    (∑ x, correlation p z F x) = 4*mass F - ∑ x,shifted p z F x := by
  unfold correlation
  rw [sum_sub_distrib,←mul_sum,sum_add_distrib,Equiv.sum_comp p (weight F)]
  change 2*(mass F+mass F)-_ = _
  ring

theorem oriented_sum (p : Grid n ≃ Grid n) (z : Grid n → ZMod n) (r : Grid n → ℤ)
    (F : Grid n → ℂ) (hz : ∀ x, z (p x) = z x) :
    Real.sqrt 2 * |∑ x, correlation p z F x| ≤
    ∑ x, coeff (z x)*((toll (r x) (r (p x))+toll (r x) (r (p.symm x)) : ℤ):ℝ) * weight F x := by
  let back := fun x => coeff (z x)*(toll (r x) (r (p.symm x)):ℝ)*weight F x
  let out := fun x => coeff (z x)*(toll (r x) (r (p x)):ℝ)*weight F x
  have split (x) :
      coeff (z x)*((toll (r x) (r (p x))+toll (r x) (r (p.symm x)) : ℤ):ℝ) * weight F x =
      out x+back x := by
    simp only [out,back,Int.cast_add]
    ring
  simp_rw [split]
  rw [sum_add_distrib,←Equiv.sum_comp p back,←sum_add_distrib]
  refine (mul_le_mul_of_nonneg_left (abs_sum_le_sum_abs _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro x _
  simp only [out,back,hz,Equiv.symm_apply_apply,weight,correlation,shifted]
  linarith only [cross_bound (F x) (F (p x)) (z x) (r x) (r (p x))]

#print axioms balanced_cost
#print axioms cost_bound
#print axioms shifted_identity
#print axioms cross_bound
#print axioms cross_sum
#print axioms oriented_sum
end ShearExpansion

namespace ShearExpansion
open Finset

variable {n : ℕ} [NeZero n]

theorem vertical_correlation (F : Grid n → ℂ) :
    Real.sqrt 2 * |∑ x, correlation (vertical 2) Prod.fst F x| ≤
    ∑ x, coeff x.1 * (channel x.1 x.2:ℝ) * weight F x := by
  simpa [channel,vertical] using oriented_sum (vertical 2) Prod.fst
    (fun x => rad x.2) F (fun _ => rfl)

theorem horizontal_correlation (F : Grid n → ℂ) :
    Real.sqrt 2 * |∑ x, correlation (horizontal 2) Prod.snd F x| ≤
    ∑ x, coeff x.2 * (channel x.2 x.1:ℝ) * weight F x := by
  simpa [channel,horizontal] using oriented_sum (horizontal 2) Prod.snd
    (fun x => rad x.1) F (fun _ => rfl)

theorem pair_correlation (F : Grid n → ℂ) (h0 : F 0 = 0) :
    Real.sqrt 2 * |(∑ x,correlation (vertical 2) Prod.fst F x) +
      ∑ x,correlation (horizontal 2) Prod.snd F x| ≤ 10*mass F := by
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (Real.sqrt_nonneg _)).trans ?_
  rw [mul_add]
  apply (add_le_add (vertical_correlation F) (horizontal_correlation F)).trans
  unfold mass
  rw [←sum_add_distrib,mul_sum]
  apply sum_le_sum
  intro x _
  by_cases hz : x=0
  · simp [weight,hz,h0]
  · have hn : x.1≠0 ∨ x.2≠0 := by
      rcases x with ⟨u,v⟩
      simpa only [Prod.mk_eq_zero,ne_eq,not_and_or] using hz
    rw [←add_mul]
    exact mul_le_mul_of_nonneg_right (diamond _ _ hn) (sq_nonneg _)

theorem combined_form (f : Grid n → ℂ) :
    (∑ x,correlation (vertical 2) Prod.fst (spectrum f) x) +
       (∑ x,correlation (horizontal 2) Prod.snd (spectrum f) x) =
       (n:ℝ)^2*(8*mass f-affineEnergy 2 f) := by
  rw [cross_sum,cross_sum,fourier_mass]
  unfold affineEnergy
  linarith only [total_shifted 2 f]

theorem strong_affine (f : Grid n → ℂ) (hf : ∑ x,f x=0) :
    |8*mass f-affineEnergy 2 f| ≤ 5*Real.sqrt 2*mass f := by
  have h := pair_correlation (spectrum f) (missing_constant f hf)
  rw [combined_form,fourier_mass,abs_mul,abs_of_nonneg (sq_nonneg (n:ℝ))] at h
  have hn : (0:ℝ)<n := by exact_mod_cast NeZero.pos n
  have ht : Real.sqrt 2 * |8*mass f-affineEnergy 2 f| ≤ 10*mass f := by
    apply le_of_mul_le_mul_left _ (pow_pos hn 2)
    linarith only [h]
  apply le_of_mul_le_mul_left _ (show 0 < Real.sqrt 2 by positivity)
  linarith only [ht,congrArg (fun z : ℝ => z*mass f)
      (Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2))]

#print axioms vertical_correlation
#print axioms horizontal_correlation
#print axioms pair_correlation
#print axioms combined_form
#print axioms strong_affine
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {n : ℕ} [NeZero n]

noncomputable def fastRate : ℝ := 5*Real.sqrt 2/8
noncomputable def fast (n : ℕ) [NeZero n] : Matrix (Grid n) (Grid n) ℝ :=
  transition (affineFour 2) 0 8
noncomputable def improvedRate := (1+fastRate)/2

theorem fast_pos : 0 < fastRate := by unfold fastRate; positivity
theorem fast_square : fastRate^2 = 25/32 := by
  unfold fastRate
  linarith only [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem fast_adj (n : ℕ) [NeZero n] : (fast n)ᵀ=fast n :=
  symmetric _ _ _

theorem fast_form (v : Grid n → ℝ) :
    v ⬝ᵥ fast n *ᵥ v = (8*mass (embed v)-affineEnergy 2 (embed v))/8 := by
  unfold fast
  rw [form_formula,mass_real,←affine_sum,four_jumps]
  ring

theorem fast_bounds (v : Grid n → ℝ) (hv : ∑ x,v x=0) :
    -fastRate*(v ⬝ᵥ v) ≤ v ⬝ᵥ fast n *ᵥ v ∧
      v ⬝ᵥ fast n *ᵥ v ≤ fastRate*(v ⬝ᵥ v) := by
  have h := abs_le.mp (strong_affine _ (embed_zero v hv))
  rw [fast_form,←mass_real]
  unfold fastRate
  constructor <;> linarith only [h.1,h.2]

theorem fast_contraction (f : Grid n → ℝ) (hf : ∑ x, f x=0) :
    fast n *ᵥ f ⬝ᵥ fast n *ᵥ f ≤ (25:ℝ)/32*(f ⬝ᵥ f) := by
  rw [←fast_square]
  exact double_bound _ (fast_adj n) _ fast_pos (preserved _ _ _)
    (fun v hv => (fast_bounds v hv).2) (fun v hv => (fast_bounds v hv).1) f hf

theorem lazy_upgrade (v : Grid n → ℝ) (hv : ∑ x,v x=0) :
    v ⬝ᵥ affineWalk n *ᵥ v ≤ improvedRate*(v ⬝ᵥ v) := by
  have h := (fast_bounds v hv).2
  unfold fast at h
  rw [form_formula] at h
  unfold affineWalk improvedRate
  rw [form_formula]
  linarith only [h]

theorem lazy_upgraded_rate : improvedRate < (941942:ℝ)/1000000 := by
  unfold improvedRate
  nlinarith only [fast_square]

theorem lazy_contraction (f : Grid n → ℝ) (hf : ∑ x, f x=0) :
    affineWalk n *ᵥ f ⬝ᵥ affineWalk n *ᵥ f ≤ improvedRate^2*(f ⬝ᵥ f) :=
  positive_bound _ (affine_symmetric n) _ (by unfold improvedRate; linarith [fast_pos])
    (preserved _ _ _) lazy_upgrade (lazy_positive _) f hf

#print axioms fast_pos
#print axioms fast_square
#print axioms fast_adj
#print axioms fast_form
#print axioms fast_bounds
#print axioms fast_contraction
#print axioms lazy_upgrade
#print axioms lazy_upgraded_rate
#print axioms lazy_contraction
end ShearExpansion

namespace ShearExpansion
open Finset

noncomputable def mixPoly (x : ℝ) :=
  (147+161*x-1232*x^2-1856*x^3+3584*x^4+4096*x^5)/4900

theorem fixed_one : mixPoly 1 = 1 := by norm_num [mixPoly]

theorem four_five (x : ℝ) :
    let b4 := (7-176*x^2+512*x^4)/343
    let b5 := (161*x-1856*x^3+4096*x^5)/2401
    mixPoly x = (2 + 49*b4 + 49*b5)/100 := by
  dsimp [mixPoly]
  ring

theorem interval_1 (x : ℝ) (ha : -221/250 ≤ x) (hb : x ≤ -2/5) :
    0 ≤ mixPoly x := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have witness : mixPoly x =
      (73620196743076/31773345136225)*(x-(-221/250))^0*((-2/5)-x)^5 +
      (17518436121880/1270933805449)*(x-(-221/250))^1*((-2/5)-x)^4 +
      (3254264129000/181561972207)*(x-(-221/250))^2*((-2/5)-x)^3 +
      (12030663500000/1270933805449)*(x-(-221/250))^3*((-2/5)-x)^2 +
      (3290086562500/1270933805449)*(x-(-221/250))^4*((-2/5)-x)^1 +
      (75434375000/181561972207)*(x-(-221/250))^5*((-2/5)-x)^0 := by
    unfold mixPoly
    ring
  rw [witness]
  positivity

theorem interval_2 (x : ℝ) (ha : -221/250 ≤ x) (hb : x ≤ -2/5) :
    mixPoly x ≤ 1/2 := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have witness : 1/2-mixPoly x =
      (524524334506924/31773345136225)*(x-(-221/250))^0*((-2/5)-x)^5 +
      (102110470128120/1270933805449)*(x-(-221/250))^1*((-2/5)-x)^4 +
      (30925423371000/181561972207)*(x-(-221/250))^2*((-2/5)-x)^3 +
      (227227149000000/1270933805449)*(x-(-221/250))^3*((-2/5)-x)^2 +
      (116338819687500/1270933805449)*(x-(-221/250))^4*((-2/5)-x)^1 +
      (3342534375000/181561972207)*(x-(-221/250))^5*((-2/5)-x)^0 := by
    unfold mixPoly
    ring
  apply sub_nonneg.mp
  rw [witness]
  positivity

theorem interval_3 (x : ℝ) (ha : -2/5 ≤ x) (hb : x ≤ 9/20) :
    0 ≤ mixPoly x := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have witness : mixPoly x =
      (6179584/248474975)*(x-(-2/5))^0*((9/20)-x)^5 +
      (24557632/347864965)*(x-(-2/5))^1*((9/20)-x)^4 +
      (221460992/347864965)*(x-(-2/5))^2*((9/20)-x)^3 +
      (501675392/347864965)*(x-(-2/5))^3*((9/20)-x)^2 +
      (259328/9938999)*(x-(-2/5))^4*((9/20)-x)^1 +
      (18712896/1739324825)*(x-(-2/5))^5*((9/20)-x)^0 := by
    unfold mixPoly
    ring
  rw [witness]
  positivity

theorem interval_4 (x : ℝ) (ha : -2/5 ≤ x) (hb : x ≤ 9/20) :
    mixPoly x ≤ 1/2 := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have witness : 1/2-mixPoly x =
      (273820416/248474975)*(x-(-2/5))^0*((9/20)-x)^5 +
      (1935442368/347864965)*(x-(-2/5))^1*((9/20)-x)^4 +
      (3698539008/347864965)*(x-(-2/5))^2*((9/20)-x)^3 +
      (3418324608/347864965)*(x-(-2/5))^3*((9/20)-x)^2 +
      (55740672/9938999)*(x-(-2/5))^4*((9/20)-x)^1 +
      (1941287104/1739324825)*(x-(-2/5))^5*((9/20)-x)^0 := by
    unfold mixPoly
    ring
  apply sub_nonneg.mp
  rw [witness]
  positivity

theorem interval_5 (x : ℝ) (ha : 9/20 ≤ x) (hb : x ≤ 221/250) :
    0 ≤ mixPoly x := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have witness : mixPoly x =
      (7309725000000/23577336901993)*(x-(9/20))^0*((221/250)-x)^5 +
      (46158470000000/23577336901993)*(x-(9/20))^1*((221/250)-x)^4 +
      (367550105200000/23577336901993)*(x-(9/20))^2*((221/250)-x)^3 +
      (1228071663712000/23577336901993)*(x-(9/20))^3*((221/250)-x)^2 +
      (1643490197768000/23577336901993)*(x-(9/20))^4*((221/250)-x)^1 +
      (19095715580637568/589433422549825)*(x-(9/20))^5*((221/250)-x)^0 := by
    unfold mixPoly
    ring
  rw [witness]
  positivity

theorem interval_6 (x : ℝ) (ha : 9/20 ≤ x) (hb : x ≤ 221/250) :
    mixPoly x ≤ 1/2 := by
  have ha' := sub_nonneg.mpr ha
  have hb' := sub_nonneg.mpr hb
  have witness : 1/2-mixPoly x =
      (758315275000000/23577336901993)*(x-(9/20))^0*((221/250)-x)^5 +
      (3781966530000000/23577336901993)*(x-(9/20))^1*((221/250)-x)^4 +
      (7288699894800000/23577336901993)*(x-(9/20))^2*((221/250)-x)^3 +
      (6428178336288000/23577336901993)*(x-(9/20))^3*((221/250)-x)^2 +
      (2184634802232000/23577336901993)*(x-(9/20))^4*((221/250)-x)^1 +
      (44909419362432/589433422549825)*(x-(9/20))^5*((221/250)-x)^0 := by
    unfold mixPoly
    ring
  apply sub_nonneg.mp
  rw [witness]
  positivity

theorem mix_interval (x : ℝ) (hx : x^2 ≤ 25/32) :
    0 ≤ mixPoly x ∧ mixPoly x ≤ 1/2 := by
  have hl : -221/250 ≤ x := by nlinarith
  have hr : x ≤ 221/250 := by nlinarith
  rcases le_total x (-2/5) with h|h
  · exact ⟨interval_1 x hl h,interval_2 x hl h⟩
  rcases le_total x (9/20) with h'|h'
  · exact ⟨interval_3 x h h',interval_4 x h h'⟩
  · exact ⟨interval_5 x h' hr,interval_6 x h' hr⟩

#print axioms fixed_one
#print axioms four_five
#print axioms interval_1
#print axioms interval_2
#print axioms interval_3
#print axioms interval_4
#print axioms interval_5
#print axioms interval_6
#print axioms mix_interval
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [Nonempty α]

theorem constant_projection (A : Matrix α α ℝ)
    (hfix : ∀ c : ℝ, A *ᵥ (fun _ => c) = (fun _ => c))
    (hgap : ∀ v : α → ℝ, (∑ x, v x) = 0 → A *ᵥ v ⬝ᵥ A *ᵥ v ≤ (25:ℝ)/32*(v ⬝ᵥ v))
    (u : α → ℝ) (hu : A *ᵥ u = u) (v : α → ℝ) (hv : ∑ x,v x=0) :
    u ⬝ᵥ v=0 := by
  let a := (∑ x,u x) / Fintype.card α
  let f : α → ℝ := fun _ => a
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=α)).ne'
  have hc : ∑ x,(u-f) x=0 := by
    simp only [Pi.sub_apply,f,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul,a]
    field_simp
    ring
  have h := hgap (u-f) hc
  rw [mulVec_sub,hu,show A *ᵥ f=f from hfix a] at h
  have hz : (u-f) ⬝ᵥ (u-f) = 0 := by linarith only [h,dot_nn (u-f)]
  have he := sub_eq_zero.mp (dotProduct_self_eq_zero.mp hz)
  rw [he]
  simp [dotProduct,f,←mul_sum,hv]

theorem eigen_alternative (A : Matrix α α ℝ) (hA : Aᵀ=A)
    (hfix : ∀ c : ℝ, A *ᵥ (fun _ => c) = (fun _ => c))
    (hgap : ∀ v : α → ℝ, (∑ x, v x) = 0 → A *ᵥ v ⬝ᵥ A *ᵥ v ≤ (25:ℝ)/32*(v ⬝ᵥ v))
    (u : α → ℝ) (hn : u≠0) (t : ℝ) (he : A *ᵥ u=t • u) :
    t^2 ≤ 25/32 ∨ (t=1 ∧ ∀ v : α → ℝ, (∑ x,v x)=0 → u ⬝ᵥ v=0) := by
  by_cases ht : t=1
  · right
    rw [ht,one_smul] at he
    exact ⟨ht,constant_projection A hfix hgap _ he⟩
  have h := adjoint_swap A hA (fun _ => 1) u
  rw [hfix,he] at h
  simp [dotProduct,←mul_sum] at h
  have hsum : ∑ x,u x=0 := by
    exact (mul_eq_zero.mp (show (t-1)*∑ x,u x=0 by linarith only [h])).resolve_left
      (sub_ne_zero.mpr ht)
  have hq := hgap u hsum
  rw [he,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul] at hq
  have hp : 0 < u ⬝ᵥ u := lt_of_le_of_ne (dot_nn u)
    (fun h' => hn (dotProduct_self_eq_zero.mp h'.symm))
  left
  apply le_of_mul_le_mul_right _ hp
  linarith only [hq]

theorem fast_fixed {n : ℕ} [NeZero n] (c : ℝ) :
    fast n *ᵥ (fun _ => c) = (fun _ => c) := by
  ext x
  rw [fast,row_formula]
  simp
  ring

#print axioms constant_projection
#print axioms eigen_alternative
#print axioms fast_fixed
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def mixture (A : Matrix α α ℝ) :=
    ((1:ℝ)/4900) • ((147:ℝ) • (1:Matrix α α ℝ) + (161:ℝ) • A -
      (1232:ℝ) • A^2 - (1856:ℝ) • A^3 + (3584:ℝ) • A^4 + (4096:ℝ) • A^5)

theorem mixture_symm (A : Matrix α α ℝ) (ha : Aᵀ=A) : (mixture A)ᵀ=mixture A := by
  simp [mixture,transpose_smul,transpose_pow,ha]

theorem vector_power (A : Matrix α α ℝ) (u : α → ℝ) (t : ℝ) (he : A *ᵥ u=t • u)
    (k : ℕ) : A^k *ᵥ u = t^k • u := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ,pow_succ,←mulVec_mulVec,he,mulVec_smul,ih,smul_smul,mul_comm]

theorem mixture_vector (A : Matrix α α ℝ) (u : α → ℝ) (t : ℝ) (he : A *ᵥ u=t • u) :
    mixture A *ᵥ u=mixPoly t • u := by
  have h := vector_power A u t he
  unfold mixture
  simp only [smul_mulVec,add_mulVec,sub_mulVec,one_mulVec,h,he]
  ext i
  simp only [Pi.smul_apply,Pi.add_apply,Pi.sub_apply,smul_eq_mul,mixPoly]
  ring

omit [DecidableEq α] in
theorem basis_pairs (B : OrthonormalBasis α ℝ (EuclideanSpace ℝ α)) (v w : α → ℝ) :
    (∑ i, ((B i).ofLp ⬝ᵥ v)*((B i).ofLp ⬝ᵥ w)) = v ⬝ᵥ w := by
  have h := B.sum_inner_mul_inner (WithLp.toLp 2 v) (WithLp.toLp 2 w)
  simp only [EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at h
  rw [dotProduct_comm v w]
  simp_rw [dotProduct_comm w] at h
  simpa only [dotProduct_comm v w] using h

theorem mult_pair (A : Matrix α α ℝ) (ha : Aᵀ=A)
    (u v : α → ℝ) (t : ℝ) (he : A *ᵥ u=t • u) :
    u ⬝ᵥ mixture A *ᵥ v = mixPoly t * (u ⬝ᵥ v) := by
  rw [adjoint_swap _ (mixture_symm _ ha),mixture_vector _ _ _ he,smul_dotProduct,
    smul_eq_mul]

#print axioms mixture_symm
#print axioms vector_power
#print axioms mixture_vector
#print axioms basis_pairs
#print axioms mult_pair
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α] [Nonempty α]

theorem spectral_filter (A : Matrix α α ℝ) (hA : Aᵀ=A)
    (hfix : ∀ c : ℝ, A *ᵥ (fun _ => c) = (fun _ => c))
    (hgap : ∀ v : α → ℝ, (∑ x, v x) = 0 → A *ᵥ v ⬝ᵥ A *ᵥ v ≤ (25:ℝ)/32*(v ⬝ᵥ v)) :
    (mixture A).PosSemidef ∧ ∀ v : α → ℝ, (∑ x, v x)=0 →
      mixture A *ᵥ v ⬝ᵥ mixture A *ᵥ v ≤ (1/4:ℝ)*(v ⬝ᵥ v) := by
  have herm : A.IsHermitian := isHermitian_iff_isSymm.mpr hA
  let B := herm.eigenvectorBasis
  let t := herm.eigenvalues
  have act (i : α) (v : α → ℝ) : (B i).ofLp ⬝ᵥ mixture A *ᵥ v =
      mixPoly (t i)*((B i).ofLp ⬝ᵥ v) :=
    mult_pair A hA _ v _ (herm.mulVec_eigenvectorBasis i)
  have dich (i : α) : (t i)^2 ≤ 25/32 ∨ (t i=1 ∧ ∀ v : α → ℝ, (∑ x,v x)=0 →
      (B i).ofLp ⬝ᵥ v=0) := by
    refine eigen_alternative A hA hfix hgap _ ?_ _ (herm.mulVec_eigenvectorBasis i)
    intro he
    exact B.orthonormal.ne_zero i (by ext j; exact congrFun he j)
  constructor
  · apply psd_from_form _ (mixture_symm A hA)
    intro v
    rw [←basis_pairs B]
    apply sum_nonneg
    intro i _
    rw [act]
    have ht : 0 ≤ mixPoly (t i) := by
      rcases dich i with hi|hi
      · exact (mix_interval _ hi).1
      · rw [hi.1,fixed_one]; norm_num
    rw [←mul_assoc,mul_comm _ (mixPoly (t i)),mul_assoc,←pow_two]
    exact mul_nonneg ht (sq_nonneg _)
  · intro v hv
    rw [←basis_pairs B,←basis_pairs B v v,mul_sum]
    apply sum_le_sum
    intro i _
    rw [act]
    rcases dich i with hi|hi
    · have h := mix_interval _ hi
      have h' := pow_le_pow_left₀ h.1 h.2 2
      have k := mul_le_mul_of_nonneg_right h' (sq_nonneg ((B i).ofLp ⬝ᵥ v))
      linarith only [k]
    · rw [hi.2 v hv]
      simp

variable {n : ℕ} [NeZero n]

theorem compressed_walk (n : ℕ) [NeZero n] :
    (mixture (fast n)).PosSemidef ∧ ∀ v : Grid n → ℝ, (∑ x, v x)=0 →
    mixture (fast n) *ᵥ v ⬝ᵥ mixture (fast n) *ᵥ v ≤ (1/4:ℝ)*(v ⬝ᵥ v) :=
  spectral_filter _ (fast_adj n) fast_fixed fast_contraction

theorem compressed_constant (c : ℝ) :
    mixture (fast n) *ᵥ (fun _ => c) = (fun _ => c) := by
  have h : fast n *ᵥ (fun _ => c) = (1:ℝ) • (fun _ => c) := by rw [fast_fixed,one_smul]
  rw [mixture_vector _ _ _ h,fixed_one,one_smul]

#print axioms spectral_filter
#print axioms compressed_walk
#print axioms compressed_constant
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
abbrev Label := Fin 4 × Bool
def other (i : Label) : Label := (i.1,!i.2)
theorem twice (i : Label) : other (other i)=i := by simp [other]

variable {α : Type} [DecidableEq α]

def actual (G : Fin 4 → α ≃ α) (i : Label) := if i.2 then G i.1 else (G i.1).symm
noncomputable def strip (G : Fin 4 → α ≃ α) (i : Label) : Matrix α α ℝ :=
   Matrix.of fun x y => entry (actual G i x) y

omit [DecidableEq α] in
theorem cancels (G : Fin 4 → α ≃ α) (i : Label) (x : α) :
    actual G (other i) (actual G i x)=x := by
  rcases i with ⟨j,t⟩
  cases t <;> simp [other,actual]

theorem total_strip (G : Fin 4 → α ≃ α) :
    (∑ i,strip G i) = (8:ℝ) • transition G 0 8 := by
  ext x y
  rw [Matrix.sum_apply,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,Matrix.smul_apply,smul_eq_mul,strip,
    Matrix.of_apply,transition,actual,ite_true,Bool.false_eq_true,ite_false,twoWays]
  ring

variable [Fintype α]

theorem strip_mul (G : Fin 4 → α ≃ α) (i : Label) (B : Matrix α α ℝ) (x y : α) :
    (strip G i * B) x y = B (actual G i x) y := by
  rw [Matrix.mul_apply]
  exact one_step (actual G i x) (fun z => B z y)

theorem matrix_cancel (G : Fin 4 → α ≃ α) (i : Label) :
    strip G i * strip G (other i) = 1 := by
  ext x y
  rw [strip_mul,strip,Matrix.of_apply,cancels,Matrix.one_apply]
  rfl

/-- At index r there are r+1 moves. Hold the first label fixed. -/
noncomputable def avoid (G : Fin 4 → α ≃ α) : ℕ → Label → Matrix α α ℝ
  | 0 => strip G
  | k+1 => fun i => strip G i * ((∑ j, avoid G k j) - avoid G k (other i))

noncomputable def wordSum (G : Fin 4 → α ≃ α) (r : ℕ) := ∑ i, avoid G r i

theorem longer (G : Fin 4 → α ≃ α) (k : ℕ) (i : Label) :
    avoid G (k+1) i = strip G i * (wordSum G k - avoid G k (other i)) := by
  rw [avoid]
  rfl

theorem avoid_nonnegative (G : Fin 4 → α ≃ α) (r : ℕ) (i : Label) (x y : α) :
    0 ≤ avoid G r i x y := by
  induction r generalizing i x with
  | zero =>
    simp only [avoid,strip,Matrix.of_apply,entry]
    split <;> norm_num
  | succ k ih =>
    rw [longer,strip_mul,Matrix.sub_apply,wordSum,Matrix.sum_apply]
    apply sub_nonneg.mpr
    exact single_le_sum (fun j _ => ih j (actual G i x)) (mem_univ (other i))

theorem words_nonnegative (G : Fin 4 → α ≃ α) (r : ℕ) (x y : α) :
    0 ≤ wordSum G r x y := by
  rw [wordSum,Matrix.sum_apply]
  exact sum_nonneg (fun _ _ => avoid_nonnegative G _ _ _ _)

#print axioms twice
#print axioms cancels
#print axioms total_strip
#print axioms strip_mul
#print axioms matrix_cancel
#print axioms avoid_nonnegative
#print axioms words_nonnegative
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [DecidableEq α] [Fintype α]

theorem length_one (G : Fin 4 → α ≃ α) :
    wordSum G 0 = (8:ℝ) • transition G 0 8 := by
  unfold wordSum
  simp only [avoid]
  exact total_strip G

theorem subtract_back (G : Fin 4 → α ≃ α) (k : ℕ) :
    wordSum G (k+1) = ((8:ℝ) • transition G 0 8) * wordSum G k -
       ∑ i, strip G i * avoid G k (other i) := by
  change (∑ i,avoid G (k+1) i) = _
  simp_rw [longer,mul_sub]
  rw [sum_sub_distrib,←sum_mul,total_strip]

theorem length_two (G : Fin 4 → α ≃ α) :
    wordSum G 1 = ((8:ℝ) • transition G 0 8) * ((8:ℝ) • transition G 0 8) -
       (8:ℝ) • (1:Matrix α α ℝ) := by
  rw [subtract_back G 0,length_one]
  simp only [avoid,matrix_cancel,sum_const,card_univ]
  have hc : Fintype.card Label = 8 := by simp [Label]
  rw [hc,←Nat.cast_smul_eq_nsmul ℝ]
  norm_num

theorem inverse_step (G : Fin 4 → α ≃ α) (k : ℕ) (i : Label) :
    strip G i * avoid G (k+1) (other i) = wordSum G k - avoid G k i := by
  rw [longer,twice,←mul_assoc,matrix_cancel,one_mul]

theorem seven_choices (G : Fin 4 → α ≃ α) (k : ℕ) :
    (∑ i,strip G i * avoid G (k+1) (other i)) = (7:ℝ) • wordSum G k := by
  simp_rw [inverse_step]
  rw [sum_sub_distrib,sum_const,card_univ]
  have hc : Fintype.card Label = 8 := by simp [Label]
  rw [hc]
  change (8:ℕ) • wordSum G k - wordSum G k = _
  rw [←Nat.cast_smul_eq_nsmul ℝ]
  ext i j
  simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  norm_num
  ring

theorem no_reversal (G : Fin 4 → α ≃ α) (k : ℕ) :
    wordSum G (k+2) = ((8:ℝ) • transition G 0 8) * wordSum G (k+1) -
      (7:ℝ) • wordSum G k := by
  rw [subtract_back,seven_choices]

theorem word_mass (G : Fin 4 → α ≃ α) (k : ℕ) (i : Label) (x : α) :
    (∑ y,avoid G k i x y) = (7:ℝ)^k := by
  induction k generalizing i x with
  | zero => simp [avoid,strip,entry]
  | succ k ih =>
    simp_rw [longer G k,strip_mul,Matrix.sub_apply,wordSum,Matrix.sum_apply]
    rw [sum_sub_distrib,sum_comm]
    simp_rw [ih]
    simp [Label,pow_succ]
    ring

#print axioms length_one
#print axioms subtract_back
#print axioms length_two
#print axioms inverse_step
#print axioms seven_choices
#print axioms no_reversal
#print axioms word_mass
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [DecidableEq α] [Fintype α]

/-- One label for the identity with multiplicity 784. Each legal
length-four word has multiplicity seven, and each length-five word one. -/
noncomputable def sampleMatrix (G : Fin 4 → α ≃ α) : Matrix α α ℝ :=
   ((1:ℝ)/39200) • ((784:ℝ) • (1:Matrix α α ℝ) + (7:ℝ) • wordSum G 3 + wordSum G 4)

theorem normalize_rule (G : Fin 4 → α ≃ α) :
    sampleMatrix G = mixture (transition G 0 8) := by
  unfold sampleMatrix mixture
  rw [no_reversal G 2,no_reversal G 1,no_reversal G 0,length_two,length_one]
  simp only [mul_sub,mul_smul_comm,mul_one,←pow_two,←pow_succ']
  norm_num
  simp only [smul_pow]
  ext i j
  simp only [Matrix.smul_apply,Matrix.add_apply,Matrix.sub_apply,smul_eq_mul]
  ring

theorem rule_nonnegative (G : Fin 4 → α ≃ α) (x y : α) :
    0 ≤ sampleMatrix G x y := by
  simp only [sampleMatrix,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.one_apply]
  have h3 := words_nonnegative G 3 x y
  have h4 := words_nonnegative G 4 x y
  split <;> positivity

theorem total_words (G : Fin 4 → α ≃ α) (k : ℕ) (x : α) :
    (∑ y,wordSum G k x y) = 8 * (7:ℝ)^k := by
  simp only [wordSum,Matrix.sum_apply]
  rw [sum_comm]
  simp_rw [word_mass]
  simp [Label]

theorem rule_probability (G : Fin 4 → α ≃ α) (x : α) : ∑ y,sampleMatrix G x y=1 := by
  simp only [sampleMatrix,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.one_apply,
    ←mul_sum,sum_add_distrib,total_words]
  norm_num

theorem small_walk (n : ℕ) [NeZero n] :
    let K : Matrix (Grid n) (Grid n) ℝ := sampleMatrix (affineFour 2)
    Kᵀ=K ∧ K.PosSemidef ∧ (∀ x y, 0 ≤ K x y) ∧ (∀ x, (∑ y,K x y)=1) ∧
    ∀ v : Grid n → ℝ, (∑ x, v x)=0 → K *ᵥ v ⬝ᵥ K *ᵥ v ≤ (1/4:ℝ)*(v ⬝ᵥ v) := by
  dsimp only
  refine ⟨?_,?_,rule_nonnegative _,rule_probability _,?_⟩ <;> rw [normalize_rule]
  · exact mixture_symm _ (fast_adj n)
  · exact (compressed_walk n).1
  · exact (compressed_walk n).2

#print axioms normalize_rule
#print axioms rule_nonnegative
#print axioms total_words
#print axioms rule_probability
#print axioms small_walk
end ShearExpansion

namespace ShearExpansion
open Finset

noncomputable def nb (x : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => x
  | k+2 => (8*x*nb x (k+1) - nb x k)/7

noncomputable def traceFactor (x : ℝ) := (64*x^2-14)^2-98
noncomputable def stride (x : ℝ) (j : ℕ) := 2^j * nb x (4*j)
noncomputable def delta (x : ℝ) (j : ℕ) := 2^j * (nb x (4*(j+1))-nb x (4*j))

theorem double_step (x : ℝ) (k : ℕ) :
    49 * nb x (k+4) = (64*x^2-14)*nb x (k+2) - nb x k := by
  simp only [nb]
  ring

theorem four_step (x : ℝ) (k : ℕ) :
    2401 * nb x (k+8) = traceFactor x * nb x (k+4) - nb x k := by
  have h1 := double_step x k
  have h2 := double_step x (k+2)
  have h3 := double_step x (k+4)
  unfold traceFactor
  linear_combination 49*h3 + (64*x^2-14)*h2 + h1

theorem stride_step (x : ℝ) (k : ℕ) :
    2401 * stride x (k+2) = 2*traceFactor x * stride x (k+1) - 4*stride x k := by
  unfold stride
  rw [show 4*(k+2)=4*k+8 by omega,show 4*(k+1)=4*k+4 by omega,pow_add,pow_add]
  linear_combination 4*(2:ℝ)^k * four_step x (4*k)

theorem delta_stride (x : ℝ) (k : ℕ) :
    delta x k = stride x (k+1)/2 - stride x k := by
  unfold delta stride
  rw [pow_succ]
  ring

theorem delta_step (x : ℝ) (k : ℕ) :
    2401 * delta x (k+2) = 2*traceFactor x * delta x (k+1) - 4*delta x k := by
  simp only [delta_stride]
  linear_combination stride_step x (k+1)/2 - stride_step x k

theorem trace_limit (x : ℝ) (hx : x^2 ≤ 25/32) : |traceFactor x| ≤ 1198 := by
  have h : -14 ≤ 64*x^2-14 := by linarith [sq_nonneg x]
  have h' : 64*x^2-14 ≤ 36 := by linarith
  unfold traceFactor
  rw [abs_le]
  constructor <;> nlinarith only [sq_nonneg (64*x^2-14),mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr h')]

theorem stable_step (u v w x : ℝ) (hx : x^2 ≤ 25/32)
    (hw : 2401*w=2*traceFactor x*v-4*u) :
    2401*|w| ≤ 2396*|v| + 4*|u| := by
  rw [←abs_of_pos (by norm_num : (0:ℝ)<2401),←abs_mul,hw]
  apply (abs_sub _ _).trans
  rw [abs_mul,abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),
    abs_of_pos (by norm_num : (0:ℝ)<4)]
  linarith only [mul_le_mul_of_nonneg_right (trace_limit x hx) (abs_nonneg v)]

#print axioms double_step
#print axioms four_step
#print axioms stride_step
#print axioms delta_stride
#print axioms delta_step
#print axioms trace_limit
#print axioms stable_step
end ShearExpansion

namespace ShearExpansion
open Finset

theorem degree_four (x : ℝ) : nb x 4 = (7-176*x^2+512*x^4)/343 := by
  simp only [nb]
  ring

theorem degree_eight (x : ℝ) :
    nb x 8 = (343 - 29792*x^2 + 394240*x^4 - 1638400*x^6 + 2097152*x^8)/823543 := by
  have h := four_step x 0
  rw [Nat.zero_add,Nat.zero_add,degree_four,nb] at h
  unfold traceFactor at h
  linarith only [h]

theorem start_four (x : ℝ) (hx : x^2 ≤ 25/32) :
    -1/40 ≤ nb x 4 ∧ nb x 4 ≤ 26/49 := by
  rw [degree_four]
  have hu : 0 ≤ (25/32:ℝ)-x^2 := sub_nonneg.mpr hx
  have hv := mul_nonneg hu (sq_nonneg x)
  constructor <;> linarith only [sq_nonneg ((25/32:ℝ)-x^2),hv,sq_nonneg (x^2),sq_nonneg (64*x^2-11)]

theorem start_difference (x : ℝ) (hx : x^2 ≤ 25/32) :
    |delta x 1| ≤ 13/24 := by
  have parts (a b : ℝ) (ha : 0≤a) (hb : 0≤b) :
      0 ≤ a^4 ∧ 0 ≤ a^3*b ∧ 0 ≤ a^2*b^2 ∧ 0 ≤ a*b^3 ∧ 0 ≤ b^4 := by
    exact ⟨by positivity,by positivity,by positivity,by positivity,by positivity⟩
  change |2^1 * (nb x 8 - nb x 4)| ≤ _
  rw [degree_eight,degree_four,abs_le]
  rcases le_total (x^2) (5/8) with h|h
  · obtain ⟨ha,hb,hc,hd,he⟩ := parts _ _ (sq_nonneg x) (sub_nonneg.mpr h)
    constructor <;> linarith only [ha,hb,hc,hd,he]
  · obtain ⟨ha,hb,hc,hd,he⟩ := parts _ _ (sub_nonneg.mpr h) (sub_nonneg.mpr hx)
    constructor <;> linarith only [ha,hb,hc,hd,he]

theorem zero_difference (x : ℝ) (hx : x^2 ≤ 25/32) :
    |delta x 0| ≤ 41/40 := by
  change |2^0*(nb x 4 - nb x 0)| ≤ _
  rw [pow_zero,one_mul,show nb x 0=1 from rfl,abs_le]
  constructor <;> linarith only [(start_four x hx).1,(start_four x hx).2]

theorem fourth_failure : nb (1/2) 4 = -5/343 := by rw [degree_four];norm_num

theorem few_blocks (x : ℝ) (hx : x^2 ≤ 25/32) (j : ℕ) :
    |stride x j| ≤ 52/49 := by
  induction j using Nat.twoStepInduction with
  | zero =>
    norm_num [stride,nb]
  | one =>
    change |2^1*nb x 4| ≤ _
    rw [abs_le]
    constructor <;> linarith only [(start_four x hx).1,(start_four x hx).2]
  | more j u v =>
    linarith only [u,v,stable_step _ _ _ x hx (stride_step x j)]

theorem few_differences (x : ℝ) (hx : x^2 ≤ 25/32) (j : ℕ) :
    |delta x (j+1)| ≤ 6/11 := by
  induction j using Nat.twoStepInduction with
  | zero => linarith only [start_difference x hx]
  | one =>
    linarith only [zero_difference x hx,start_difference x hx,
      stable_step _ _ _ x hx (delta_step x 0)]
  | more j u v =>
    linarith only [u,v,stable_step _ _ _ x hx (delta_step x (j+1))]

#print axioms degree_four
#print axioms degree_eight
#print axioms start_four
#print axioms start_difference
#print axioms zero_difference
#print axioms fourth_failure
#print axioms few_blocks
#print axioms few_differences
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def walkMean (G : Fin 4 → α ≃ α) : ℕ → Matrix α α ℝ
  | 0 => 1
  | j+1 => ((1:ℝ)/(8*7^j)) • wordSum G j

theorem nb_rec (t : ℝ) (k : ℕ) :
    nb t (k+2) = (8*t*nb t (k+1)-nb t k)/7 := by rw [nb]

theorem word_mode (G : Fin 4 → α ≃ α) (u : α → ℝ) (t : ℝ)
    (he : transition G 0 8 *ᵥ u=t • u) (k : ℕ) :
    wordSum G k *ᵥ u = (8*7^k*nb t (k+1)) • u := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [length_one,smul_mulVec,he,smul_smul]
    simp [nb]
  | one =>
    rw [length_two,sub_mulVec,←mulVec_mulVec]
    simp only [smul_mulVec,mulVec_smul,one_mulVec,he,nb]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul]
    ring
  | more k h0 h1 =>
    rw [no_reversal,sub_mulVec,←mulVec_mulVec,h1,smul_mulVec,smul_mulVec,h0,
      mulVec_smul,he,show nb t (k+2+1) =
        (8*t*nb t (k+1+1)-nb t (k+1))/7 from nb_rec t (k+1)]
    ext i
    simp only [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,pow_add]
    ring

theorem mean_mode (G : Fin 4 → α ≃ α) (u : α → ℝ) (t : ℝ)
    (he : transition G 0 8 *ᵥ u=t • u) (k : ℕ) :
    walkMean G k *ᵥ u = nb t k • u := by
  cases k with
  | zero => simp [walkMean,nb]
  | succ k =>
    rw [walkMean,smul_mulVec,word_mode G u t he,smul_smul]
    congr 1
    field_simp

theorem mean_positive (G : Fin 4 → α ≃ α) (k : ℕ) (x y : α) :
    0 ≤ walkMean G k x y := by
  cases k with
  | zero => simp [walkMean,Matrix.one_apply];split <;> norm_num
  | succ k =>
    rw [walkMean,Matrix.smul_apply,smul_eq_mul]
    exact mul_nonneg (by positivity) (words_nonnegative G _ _ _)

theorem mean_constant (G : Fin 4 → α ≃ α) (k : ℕ) (x : α) :
    ∑ y,walkMean G k x y=1 := by
  cases k with
  | zero => simp [walkMean,Matrix.one_apply]
  | succ k =>
    simp only [walkMean,Matrix.smul_apply,smul_eq_mul,←mul_sum,total_words]
    field_simp


#print axioms nb_rec
#print axioms word_mode
#print axioms mean_mode
#print axioms mean_positive
#print axioms mean_constant
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

theorem commutes (G : Fin 4 → α ≃ α) (k : ℕ) :
    Commute ((8:ℝ) • transition G 0 8) (wordSum G k) := by
  induction k using Nat.twoStepInduction with
  | zero =>
    rw [length_one]
  | one =>
    rw [length_two]
    exact ((Commute.refl _).mul_right (Commute.refl _)).sub_right
      ((Commute.one_right _).smul_right _)
  | more k h0 h1 =>
    rw [no_reversal]
    exact ((Commute.refl _).mul_right h1).sub_right (h0.smul_right _)

theorem matrix_reverse (G : Fin 4 → α ≃ α) (k : ℕ) :
    (wordSum G k)ᵀ = wordSum G k := by
  induction k using Nat.twoStepInduction with
  | zero => rw [length_one,transpose_smul,symmetric]
  | one =>
    rw [length_two,transpose_sub,transpose_mul,transpose_smul,symmetric,
      transpose_smul,transpose_one]
  | more k h0 h1 =>
    rw [no_reversal,transpose_sub,transpose_mul,h1,transpose_smul,symmetric,
      transpose_smul,h0,(commutes G (k+1)).eq]

theorem mean_reverse (G : Fin 4 → α ≃ α) (k : ℕ) :
    (walkMean G k)ᵀ = walkMean G k := by
  cases k with
  | zero => rw [walkMean,transpose_one]
  | succ k => rw [walkMean,transpose_smul,matrix_reverse]

theorem mean_unit (G : Fin 4 → α ≃ α) (k : ℕ) (c : ℝ) :
    walkMean G k *ᵥ (fun _ => c) = (fun _ => c) := by
  ext x
  change (∑ y,walkMean G k x y*c)=c
  rw [←sum_mul,mean_constant,one_mul]

theorem nb_unit (k : ℕ) : nb 1 k = 1 := by
  induction k using Nat.twoStepInduction with
  | zero => rfl
  | one => rfl
  | more k h0 h1 => rw [nb_rec,h0,h1]; norm_num

theorem constant_change (G : Fin 4 → α ≃ α) (k j : ℕ) (c : ℝ) :
    (walkMean G k - walkMean G j) *ᵥ (fun _ => c) = 0 := by
  rw [sub_mulVec,mean_unit,mean_unit,sub_self]

theorem cost_change (G : Fin 4 → α ≃ α) (k j : ℕ) (x : α) :
    (∑ y, |(walkMean G k - walkMean G j) x y|) ≤ 2 := by
  have h (y) : |(walkMean G k - walkMean G j) x y| ≤ walkMean G k x y+walkMean G j x y := by
    rw [Matrix.sub_apply]
    simpa only [abs_of_nonneg (mean_positive G k x y),abs_of_nonneg (mean_positive G j x y)]
      using abs_sub (walkMean G k x y) (walkMean G j x y)
  apply (sum_le_sum (s:=univ) (fun y _ => h y)).trans
  rw [sum_add_distrib,mean_constant,mean_constant]
  norm_num

#print axioms commutes
#print axioms matrix_reverse
#print axioms mean_reverse
#print axioms mean_unit
#print axioms nb_unit
#print axioms constant_change
#print axioms cost_change
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {n : ℕ} [NeZero n]

theorem spectral_test (M : Matrix (Grid n) (Grid n) ℝ) (hM : Mᵀ=M) (F : ℝ → ℝ) (b : ℝ)
    (action : ∀ (u : Grid n → ℝ) (t : ℝ), fast n *ᵥ u=t • u → M *ᵥ u=F t • u)
    (bound : ∀ t : ℝ, t^2≤25/32 → |F t| ≤ b)
    (v : Grid n → ℝ) (hv : F 1 = 0 ∨ (∑ x,v x)=0) :
    M *ᵥ v ⬝ᵥ M *ᵥ v ≤ b^2*(v ⬝ᵥ v) := by
  have herm : (fast n).IsHermitian := isHermitian_iff_isSymm.mpr (fast_adj _)
  let B := herm.eigenvectorBasis
  let t := herm.eigenvalues
  rw [←basis_pairs B,←basis_pairs B v v,mul_sum]
  apply sum_le_sum
  intro i _
  have hn : (B i).ofLp ≠ 0 := by
    intro he
    exact B.orthonormal.ne_zero i (by ext j; exact congrFun he j)
  have ht : fast n *ᵥ (B i).ofLp = t i • (B i).ofLp := herm.mulVec_eigenvectorBasis i
  rw [adjoint_swap _ hM,action _ _ ht,smul_dotProduct,smul_eq_mul]
  rcases eigen_alternative _ (fast_adj _) fast_fixed fast_contraction _ hn _ ht with hi|hi
  · have hb := pow_le_pow_left₀ (abs_nonneg _) (bound _ hi) 2
    rw [sq_abs] at hb
    linarith only [mul_le_mul_of_nonneg_right hb (sq_nonneg ((B i).ofLp ⬝ᵥ v))]
  · rcases hv with h|h
    · rw [hi.1,h,zero_mul,zero_mul,←pow_two]
      exact mul_nonneg (sq_nonneg _) (sq_nonneg _)
    · rw [hi.2 v h]
      simp

noncomputable def block (n : ℕ) [NeZero n] (k : ℕ) : Matrix (Grid n) (Grid n) ℝ :=
  walkMean (affineFour 2) (4*k)

theorem block_norm (v : Grid n → ℝ) (hv : ∑ x,v x=0) (k : ℕ) :
    block n k *ᵥ v ⬝ᵥ block n k *ᵥ v ≤ ((52:ℝ)/49/2^k)^2*(v ⬝ᵥ v) := by
  apply spectral_test _ (mean_reverse _ _) (fun t => nb t (4*k)) _
    (fun u t he => mean_mode _ u t he (4*k)) _ v (.inr hv)
  intro t ht
  have h := few_blocks t ht k
  rw [stride,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^k),mul_comm] at h
  exact (le_div_iff₀ (by positivity : (0:ℝ)<2^k)).2 h

noncomputable def inc (n : ℕ) [NeZero n] (k : ℕ) :=
   block n (k+1)-block n k

noncomputable def incrementRate (k : ℕ) : ℝ := if k=0 then 41/40 else (6/11)/2^k

theorem increment_norm (v : Grid n → ℝ) (k : ℕ) :
    inc n k *ᵥ v ⬝ᵥ inc n k *ᵥ v ≤ (incrementRate k)^2*(v ⬝ᵥ v) := by
  have hm : (inc n k)ᵀ = inc n k := by
    unfold inc block
    rw [transpose_sub,mean_reverse,mean_reverse]
  apply spectral_test _ hm (fun t => nb t (4*(k+1)) - nb t (4*k)) _
    _ _ v (.inl (by rw [nb_unit,nb_unit,sub_self]))
  · intro u t he
    unfold inc block
    rw [sub_mulVec,mean_mode _ u t he,mean_mode _ u t he,sub_smul]
  · intro t ht
    unfold incrementRate
    cases k with
    | zero => simpa only [delta,pow_zero,one_mul,ite_true] using zero_difference t ht
    | succ k =>
      have h := few_differences t ht k
      rw [delta,abs_mul,abs_of_pos (by positivity : 0 < (2:ℝ)^(k+1)),mul_comm] at h
      simp only [Nat.succ_ne_zero,ite_false]
      exact (le_div_iff₀ (by positivity : (0:ℝ)<2^(k+1))).2 h

#print axioms spectral_test
#print axioms block_norm
#print axioms increment_norm
end ShearExpansion

namespace ShearExpansion
open Finset

noncomputable def wgt : ℝ := 159 / 100
noncomputable def levelPrice : ℕ → ℝ
  | 0 => 1
  | i+1 => incrementRate i

theorem level_nonnegative (i : ℕ) : 0 ≤ levelPrice i := by
  cases i with
  | zero => norm_num [levelPrice]
  | succ k =>
    rw [levelPrice,incrementRate]
    split <;> positivity

theorem terms_after_first (k : ℕ) :
    wgt^(k+2)*levelPrice (k+2) = (6/11*wgt)*(wgt/2)^(k+1) := by
  simp only [levelPrice,incrementRate,Nat.succ_ne_zero,ite_false]
  rw [div_pow]
  ring

theorem geometric_rate (m : ℕ) :
    (∑ k∈range m,(wgt/2)^(k+1)) ≤ (159:ℝ)/41 := by
  induction m with
  | zero => norm_num
  | succ n ih =>
    rw [sum_range_succ']
    have h : (∑ k∈range n,(wgt/2)^(k+1+1)) = (∑ k∈range n,(wgt/2)^(k+1))*(wgt/2) := by
      rw [sum_mul]
      simp only [pow_succ]
    rw [h,zero_add,pow_one]
    unfold wgt at *
    linarith only [ih]

theorem level_sum (n : ℕ) : (∑ j∈range n,wgt^j*levelPrice j) ≤ 6 := by
  cases n with
  | zero => norm_num
  | succ m =>
    cases m with
    | zero => norm_num [levelPrice]
    | succ r =>
      rw [sum_range_succ',sum_range_succ']
      simp_rw [terms_after_first]
      rw [←mul_sum]
      have h := geometric_rate r
      norm_num [levelPrice,incrementRate,wgt] at h ⊢
      linarith only [h]

theorem depth_reduction (s : ℕ) :
    (4:ℝ)^s ≤ wgt^(3*s) := by
  rw [pow_mul]
  exact pow_le_pow_left₀ (by norm_num) (by norm_num [wgt]) s

theorem sparse_tail (m n s : ℕ) (bad : Finset (Fin m → ℕ))
    (cut : ∀ a∈bad,s ≤ ∑ i,a i) (cap : ∀ a∈bad,∀ i,a i<n) :
    (∑ a∈bad,∏ i,levelPrice (a i)) ≤ 6^m / wgt^s := by
  have a : 1 ≤ wgt := by
    norm_num [wgt]
  let B := Fintype.piFinset (fun _i : Fin m => range n)
  have subset : bad ⊆ B := by
    intro u hu
    exact Fintype.mem_piFinset.mpr (fun i => mem_range.mpr (cap u hu i))
  have z : ∑ u∈B,∏ i, (wgt)^(u i)*levelPrice (u i) ≤ 6^m := by
    have q := prod_univ_sum (fun _i : Fin m => range n)
      (fun (_i : Fin m) (j : ℕ) => (wgt)^j*levelPrice j)
    unfold B
    rw [←q,prod_const,card_univ,Fintype.card_fin]
    apply pow_le_pow_left₀ _ (level_sum n)
    exact sum_nonneg (fun i _ => mul_nonneg (by unfold wgt;positivity) (level_nonnegative i))
  rw [le_div_iff₀ (by unfold wgt;positivity),sum_mul]
  apply le_trans _ z
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg subset
    (fun u _ _ => prod_nonneg (fun i _ => mul_nonneg (by unfold wgt;positivity) (level_nonnegative (u i)))))
  apply sum_le_sum
  intro u hu
  rw [prod_mul_distrib,prod_pow_eq_pow_sum,mul_comm]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ a (cut u hu))
    (prod_nonneg (fun i _=>level_nonnegative (u i)))

theorem rule_error {m n s : ℕ} (bad : Finset (Fin m → ℕ))
    (cut : ∀ a∈bad,s ≤ ∑ i,a i) (cap : ∀ a∈bad,∀ i,a i<n)
    (x : (Fin m → ℕ) → ℝ) (h : ∀ a∈bad,|x a| ≤ ∏ i,levelPrice (a i)) :
    |∑ a∈bad,x a| ≤ 6^m / wgt^s :=
  (abs_sum_le_sum_abs _ _).trans ((sum_le_sum h).trans (sparse_tail m n s bad cut cap))


#print axioms level_nonnegative
#print axioms terms_after_first
#print axioms geometric_rate
#print axioms level_sum
#print axioms depth_reduction
#print axioms sparse_tail
#print axioms rule_error
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

noncomputable def flag (S : Finset α) (i : α) := if i∈S then (1:ℝ) else 0

theorem flag_sum (S : Finset α) : ∑ i,flag S i = (S.card:ℝ) := by
  simp [flag]

theorem flag_size (S : Finset α) : flag S ⬝ᵥ flag S = (S.card:ℝ) := by
  rw [dot_sq]
  simp [flag]

omit [DecidableEq α] in
theorem dot_bound (u v : α → ℝ) :
    (u ⬝ᵥ v)^2 ≤ (u ⬝ᵥ u)*(v ⬝ᵥ v) := by
  rw [dot_sq,dot_sq]
  exact sum_mul_sq_le_sq_mul_sq univ u v

variable [Nonempty α]

theorem centered (S : Finset α) :
    let a := (S.card:ℝ)/Fintype.card α
    let f := flag S - (fun _ => a)
    (∑ i,f i)=0 ∧ f ⬝ᵥ f ≤ (S.card:ℝ) := by
  let a := (S.card:ℝ)/Fintype.card α
  let u : α → ℝ := fun _ => a
  have hn : (Fintype.card α : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_pos (α:=α)).ne'
  have he : ∑ i,(flag S-u) i=0 := by
    simp only [Pi.sub_apply,sum_sub_distrib,flag_sum,u,sum_const,card_univ,nsmul_eq_mul,a]
    field_simp
    ring
  have horth : (flag S-u) ⬝ᵥ u=0 := by
    unfold dotProduct
    change ∑ i,(flag S-u) i*a=0
    rw [←sum_mul,he,zero_mul]
  refine ⟨he,?_⟩
  change (flag S-u) ⬝ᵥ (flag S-u) ≤ _
  rw [dotProduct_sub,horth,sub_zero,sub_dotProduct,flag_size,dotProduct_comm u]
  rw [sub_dotProduct] at horth
  linarith only [horth,dot_nn u]

theorem counts (M : Matrix α α ℝ) (e : ℝ) (he : 0 ≤ e)
    (hc : ∀ c : ℝ, M *ᵥ (fun _ => c) = (fun _ => c))
    (hn : ∀ v : α → ℝ, (∑ i,v i)=0 → M *ᵥ v ⬝ᵥ M *ᵥ v ≤ e^2*(v ⬝ᵥ v))
    (S T : Finset α) :
    |flag S ⬝ᵥ M *ᵥ flag T - (S.card:ℝ)*T.card/Fintype.card α| ≤
       e*Real.sqrt ((S.card:ℝ)*T.card) := by
  let a := (T.card:ℝ)/Fintype.card α
  let g := flag T - (fun _ => a)
  have hsum : ∑ i,g i=0 := (centered T).1
  have hsize : g ⬝ᵥ g ≤ (T.card:ℝ) := (centered T).2
  have h := (dot_bound (flag S) (M *ᵥ g)).trans
    (mul_le_mul_of_nonneg_left ((hn g hsum).trans
      (mul_le_mul_of_nonneg_left hsize (sq_nonneg _))) (dot_nn _))
  have hu : flag S ⬝ᵥ M *ᵥ g = flag S ⬝ᵥ M *ᵥ flag T -
      (S.card:ℝ)*T.card/Fintype.card α := by
    unfold g
    rw [mulVec_sub,hc,dotProduct_sub]
    congr 1
    unfold dotProduct
    rw [←sum_mul,flag_sum]
    unfold a
    ring
  rw [flag_size] at h
  rw [←hu]
  have hpos : 0 ≤ e*Real.sqrt ((S.card:ℝ)*T.card) := by positivity
  have sq := Real.sq_sqrt (by positivity : 0 ≤ (S.card:ℝ)*T.card)
  have z : |flag S ⬝ᵥ M *ᵥ g|^2 ≤ (e*Real.sqrt ((S.card:ℝ)*T.card))^2 := by
    rw [sq_abs,mul_pow,sq]
    linarith only [h]
  nlinarith only [hpos,z]

#print axioms flag_sum
#print axioms flag_size
#print axioms dot_bound
#print axioms centered
#print axioms counts
end ShearExpansion

namespace ShearExpansion
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α]

theorem power_form (A : Matrix α α ℝ) (hA : Aᵀ=A) (l : ℕ) :
    (A^(2*l)).PosSemidef := by
  apply psd_from_form _ (by rw [transpose_pow,hA])
  intro v
  rw [two_mul,pow_add,←mulVec_mulVec,
    adjoint_swap (A^l) (by rw [transpose_pow,hA])]
  exact dot_nn _

theorem repeat_mean (A : Matrix α α ℝ) (c : ℝ) (hc : 0≤c)
    (hs : ∀ v, (∑ x,v x)=0 → (∑ x,(A *ᵥ v) x)=0)
    (h : ∀ v : α → ℝ,(∑ x,v x)=0 → A *ᵥ v ⬝ᵥ A *ᵥ v ≤ c*(v ⬝ᵥ v))
    (k : ℕ) (v : α → ℝ) (hv : ∑ x,v x=0) :
    (∑ x,(A^k *ᵥ v) x)=0 ∧ A^k *ᵥ v ⬝ᵥ A^k *ᵥ v ≤ c^k*(v ⬝ᵥ v) := by
  induction k with
  | zero => simp [hv]
  | succ k ih =>
    rw [pow_succ',←mulVec_mulVec,pow_succ',mul_assoc]
    exact ⟨hs _ ih.1,(h _ ih.1).trans (mul_le_mul_of_nonneg_left ih.2 hc)⟩

variable {n : ℕ} [NeZero n]

theorem plain_thirty_two (v : Grid n → ℝ) (hv : ∑ x,v x=0) :
    (plainWalk n ^ 32).PosSemidef ∧
    plainWalk n ^ 32 *ᵥ v ⬝ᵥ plainWalk n ^ 32 *ᵥ v ≤ (1/4:ℝ)*(v ⬝ᵥ v) := by
  refine ⟨power_form _ (plain_symmetric n) 16,?_⟩
  apply (repeat_mean _ _ (sq_nonneg plainRate) (preserved _ _ _) raw_contraction 32 v hv).2.trans
  apply mul_le_mul_of_nonneg_right _ (dot_nn v)
  rw [←pow_mul]
  apply (pow_le_pow_left₀ (by linarith only [plain_lower] : 0 ≤ plainRate) plain_slack.le _).trans
  norm_num

theorem affine_six (v : Grid n → ℝ) (hv : ∑ x,v x=0) :
    (fast n ^ 6).PosSemidef ∧
    fast n ^ 6 *ᵥ v ⬝ᵥ fast n ^ 6 *ᵥ v ≤ (1/4:ℝ)*(v ⬝ᵥ v) := by
  refine ⟨power_form _ (fast_adj n) 3,?_⟩
  apply (repeat_mean (fast n) (25/32) (by norm_num) (preserved _ _ _)
    fast_contraction 6 v hv).2.trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (dot_nn v)

theorem block_telescope (n : ℕ) [NeZero n] (k : ℕ) :
    1 + ∑ i∈range k,inc n i = block n k := by
  unfold inc
  rw [sum_range_sub (block n)]
  have hz : block n 0=1 := by simp [block,walkMean]
  rw [hz]
  abel

theorem expansion_for_slots (S T : Finset (Grid n)) :
    |flag S ⬝ᵥ block n 38 *ᵥ flag T - (S.card:ℝ)*T.card/Fintype.card (Grid n)| ≤
       (1/(2:ℝ)^37)*Real.sqrt ((S.card:ℝ)*T.card) := by
  apply counts _ _ (by positivity) (mean_unit _ _) _ S T
  intro v hv
  apply (block_norm v hv 38).trans
  exact mul_le_mul_of_nonneg_right (by norm_num) (dot_nn _)

#print axioms power_form
#print axioms repeat_mean
#print axioms plain_thirty_two
#print axioms affine_six
#print axioms block_telescope
#print axioms expansion_for_slots
end ShearExpansion

