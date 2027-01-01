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
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
namespace ProbeChecks
open Finset

structure Mesh where
  base : ℝ
  step : ℝ
  start : 1 ≤ base
  short : base^2 < 2

theorem base_pos (h : Mesh) : 0<h.base := zero_lt_one.trans_le h.start

def plain (z : ℝ) : Mesh := ⟨1,z,le_rfl,by norm_num⟩

/-- Homogeneous form of a support line for the selection functional. -/
noncomputable def line (h : Mesh) (j : ℕ) (m t : ℝ) :=
  ((1-h.step)^j/h.base) * ((1+h.base+j*h.step)*m-t)

noncomputable def profile (h : Mesh) : ℕ → ℝ → ℝ → ℝ
  | 0, x, t => max 0 (line h 0 |x| t)
  | j+1, x, t => max (profile h j x t) (line h (j+1) |x| t)

variable {h : Mesh} {x y t s : ℝ} {N j : ℕ}

theorem profile_pos (h : Mesh) (N : ℕ) (x t : ℝ) : 0 ≤ profile h N x t := by
  induction N with
  | zero => exact le_max_left _ _
  | succ N ih => exact ih.trans (le_max_left _ _)

theorem profile_line (h : Mesh) (x t : ℝ) (q : j ≤ N) :
    line h j |x| t ≤ profile h N x t := by
  induction N with
  | zero =>
    have : j=0 := by omega
    subst j
    exact le_max_right _ _
  | succ N ih =>
    by_cases u : j=N+1
    · subst j
      exact le_max_right _ _
    exact (ih (by omega)).trans (le_max_left _ _)

theorem best_index (h : Mesh) (N : ℕ) (x t : ℝ) (p : 0 < profile h N x t) :
    ∃ j ≤ N, profile h N x t=line h j |x| t ∧
      (j=0 ∨ line h (j-1) |x| t < line h j |x| t) := by
  induction N with
  | zero =>
    refine ⟨0,le_rfl,?_,Or.inl rfl⟩
    rw [profile] at *
    exact max_eq_right (lt_of_eq_of_lt rfl (by simpa using p)).le
  | succ N ih =>
    rw [profile] at p ⊢
    rcases le_or_gt (line h (N+1) |x| t) (profile h N x t) with l|l
    · rw [max_eq_left l] at p ⊢
      obtain ⟨j,hj,b,c⟩ := ih p
      exact ⟨j,by omega,b,c⟩
    · exact ⟨N+1,le_rfl,max_eq_right l.le,Or.inr
        ((profile_line h x t (le_refl N)).trans_lt l)⟩

theorem previous_gap (hp : 0<h.step) (hl : h.step<1) (j : ℕ) (m t : ℝ)
    (e : line h j m t < line h (j+1) m t) : (h.base+(↑(j+1):ℝ)*h.step)*m<t := by
  simp only [line,pow_succ,Nat.cast_add,Nat.cast_one,div_mul_eq_mul_div] at e
  rw [div_lt_div_iff_of_pos_right (base_pos h)] at e
  simp only [mul_assoc] at e
  have c := lt_of_mul_lt_mul_left e (pow_nonneg (sub_nonneg.mpr hl.le) j)
  apply lt_of_mul_lt_mul_left _ hp.le
  push_cast
  linarith

theorem active_line (hp : 0<h.step) (hl : h.step<1) (p : 0 < profile h N x t) (u : h.base*|x|<t) :
    ∃ j ≤ N, profile h N x t=line h j |x| t ∧ (1+h.base+j*h.step)*|x|< t+|x| := by
  obtain ⟨j,hj,e,prior⟩ := best_index h N x t p
  refine ⟨j,hj,e,?_⟩
  cases j with
  | zero => push_cast;linarith
  | succ j =>
    have a := previous_gap hp hl j |x| t (prior.resolve_left (by omega))
    push_cast at *
    linarith

#print axioms base_pos
#print axioms profile_pos
#print axioms profile_line
#print axioms best_index
#print axioms previous_gap
#print axioms active_line
end ProbeChecks


namespace ProbeChecks
open Finset

variable {h : Mesh} {x y t s : ℝ} {N j : ℕ}

theorem line_pos_weight (hp : h.step<1) (j : ℕ) : 0<((1-h.step)^j/h.base) :=
  div_pos (pow_pos (sub_pos.mpr hp) j) (base_pos h)

theorem profile_scale (h : Mesh) (N : ℕ) (x t : ℝ) (hs : 0≤s) :
    profile h N (s*x) (s*t) = s*profile h N x t := by
  have p : ∀ j : ℕ, line h j |s*x| (s*t)=s*line h j |x| t := by
    intro j
    rw [abs_mul,abs_of_nonneg hs]
    unfold line
    ring
  induction N with
  | zero => rw [profile,profile,p,mul_max_of_nonneg _ _ hs,mul_zero]
  | succ N ih => rw [profile,profile,ih,p,mul_max_of_nonneg _ _ hs]

theorem profile_subadd (hp : 0<h.step) (hl : h.step<1) (N : ℕ) (x y t s : ℝ) :
    profile h N (x+y) (t+s) ≤ profile h N x t + profile h N y s := by
  have bh := base_pos h
  by_cases p : 0 < profile h N (x+y) (t+s)
  · obtain ⟨j,hj,e,_⟩ := best_index h _ _ _ p
    rw [e]
    refine le_trans ?_ (add_le_add (profile_line h x t hj) (profile_line h y s hj))
    unfold line
    rw [←mul_add]
    apply mul_le_mul_of_nonneg_left _ (line_pos_weight hl _).le
    linarith [mul_le_mul_of_nonneg_left (abs_add_le x y)
      (show 0≤(1:ℝ)+h.base+j*h.step by positivity)]
  · exact (not_lt.mp p).trans (add_nonneg (profile_pos _ _ _ _) (profile_pos _ _ _ _))

theorem line_upper (hp : 0<h.step) (hl : h.step<1) (j : ℕ) :
    ((1-h.step)^j/h.base)*(h.base+j*h.step) ≤ 1 := by
  rw [div_mul_eq_mul_div,div_le_iff₀ (base_pos h),one_mul]
  induction j with
  | zero => simp
  | succ j ih =>
    apply le_trans _ ih
    rw [pow_succ,mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg (sub_nonneg.mpr hl.le) _)
    push_cast
    linarith [sq_nonneg h.step, mul_nonneg (Nat.cast_nonneg (α:=ℝ) j)
      (sq_nonneg h.step),mul_le_mul_of_nonneg_right h.start hp.le]

theorem profile_cap (hp : 0<h.step) (hl : h.step<1) (N : ℕ) (hx : |x|≤1) :
    profile h N x 1 ≤ 1 := by
  have bh := base_pos h
  by_cases p : 0 < profile h N x 1
  · obtain ⟨j,_,e,_⟩ := best_index h _ _ _ p
    rw [e]
    refine le_trans ?_ (line_upper hp hl j)
    apply mul_le_mul_of_nonneg_left _ (line_pos_weight hl j).le
    linarith [mul_le_mul_of_nonneg_left hx (show 0≤(1:ℝ)+h.base+j*h.step by positivity)]
  · exact (not_lt.mp p).trans zero_le_one

theorem profile_at_one (hp : 0<h.step) (hl : h.step<1) (N : ℕ) (hx : |x|=1) :
    profile h N x 1 = 1 := by
  apply le_antisymm (profile_cap hp hl N hx.le)
  have p := profile_line h x 1 (Nat.zero_le N)
  have c : line h 0 |x| 1 = 1 := by
    have u := base_pos h
    rw [line,hx]
    push_cast
    field_simp
    ring
  rw [c] at p
  exact p

theorem active_mean (hl : h.step<1) (p : 0 < profile h N x 1) : 0 < |x| := by
  obtain ⟨j,_,e,_⟩ := best_index h _ _ _ p
  by_contra! c
  rw [e,le_antisymm c (abs_nonneg _),line,mul_zero] at p
  linarith [line_pos_weight hl j]

theorem profile_cont {E : Type*} [TopologicalSpace E] {f g : E → ℝ}
    (hf : Continuous f) (hg : Continuous g) (h : Mesh) (N : ℕ) :
    Continuous (fun x => profile h N (f x) (g x)) := by
  induction N with
  | zero =>
    simp only [profile,line]
    exact continuous_const.max (continuous_const.mul
      ((continuous_const.mul hf.abs).sub hg))
  | succ N ih =>
    simp only [profile,line]
    exact ih.max (continuous_const.mul ((continuous_const.mul hf.abs).sub hg))

#print axioms line_pos_weight
#print axioms profile_scale
#print axioms profile_subadd
#print axioms line_upper
#print axioms profile_cap
#print axioms profile_at_one
#print axioms active_mean
#print axioms profile_cont
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
abbrev Op (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E
def symmetric (A : Op E) := ∀ x y : E, ⟪x,A y⟫_ℝ=⟪A x,y⟫_ℝ
noncomputable def ev (A : Op E) (v : E) : ℝ := ⟪v,A v⟫_ℝ

theorem ev_smul (A : Op E) (v : E) (t : ℝ) :
    ev A (t • v)=t^2*ev A v := by
  simp only [ev,map_smul,real_inner_smul_left,real_inner_smul_right]
  ring

theorem ev_add (A : Op E) (sym : symmetric A) (v w : E) (t : ℝ) :
    ev A (v+t • w)=ev A v+2*t*⟪v,A w⟫_ℝ+t^2*ev A w := by
  simp only [ev,map_add,map_smul,inner_add_left,inner_add_right,
    real_inner_smul_left,real_inner_smul_right]
  rw [sym v w, real_inner_comm w (A v)]
  ring

theorem squared_norm (v w : E) (t : ℝ) :
    ‖v+t • w‖^2=‖v‖^2+2*t*⟪v,w⟫_ℝ+t^2*‖w‖^2 := by
  rw [norm_add_sq_real,real_inner_smul_right,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

structure Reflection (A : Op E) : Prop where
  sym : symmetric A
  sq : A * A = 1

def related (P : ι → Op E) : Prop :=
  (∀ i, Reflection (P i)) ∧ (∀ i j, P i * P j = P j * P i ∨ P i * P j = -(P j * P i))

theorem reflection_apply {A : Op E} (ha : Reflection A) (v : E) :
    A (A v) = v := by
  change (A * A) v = v
  rw [ha.sq]
  rfl

theorem reflection_neg {A : Op E} (ha : Reflection A) : Reflection (-A) := by
  constructor
  · intro x y
    simp [ha.sym x y]
  · rw [neg_mul_neg,ha.sq]

theorem reflection_unit {A : Op E} (ha : Reflection A) (v : E) : ‖A v‖ = ‖v‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [←real_inner_self_eq_norm_sq,←ha.sym,reflection_apply ha,real_inner_self_eq_norm_sq]

theorem ev_le_one {A : Op E} (ha : Reflection A) (v : E) (hv : ‖v‖=1) : |ev A v|≤1 := by
  have t := abs_real_inner_le_norm v (A v)
  simpa only [ev,reflection_unit ha,hv,one_mul] using t

theorem inner_cancel {A B : Op E} (ha : Reflection A) (hb : Reflection B)
    (h : A*B = -(B*A)) (v : E) : ⟪A v,B v⟫_ℝ=0 := by
  have e : A (B v) = -B (A v) := by
    change (A*B) v = -B (A v)
    rw [h]
    rfl
  have u := ha.sym v (B v)
  rw [e,inner_neg_right,hb.sym,real_inner_comm (A v) (B v)] at u
  linarith

theorem two_orthogonal {u v x : E} (hc : ⟪u,v⟫_ℝ=0)
    (hu : ‖u‖=1) (hv : ‖v‖=1) (hx : ‖x‖=1) :
    ⟪x,u⟫_ℝ^2 + ⟪x,v⟫_ℝ^2 ≤ 1 := by
  have h := sq_nonneg ‖x - (⟪x,u⟫_ℝ • u + ⟪x,v⟫_ℝ • v)‖
  rw [norm_sub_sq_real,norm_add_sq_real] at h
  simp only [norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,hu,hv,hx,inner_add_right,
    real_inner_smul_left,real_inner_smul_right,hc] at h
  linarith

theorem anti_bound {A B : Op E} (ha : Reflection A) (hb : Reflection B)
    (h : A*B = -(B*A)) {v : E} (hv : ‖v‖=1) : ev A v^2 + ev B v^2 ≤ 1 := by
  exact two_orthogonal (inner_cancel ha hb h v) ((reflection_unit ha v).trans hv)
    ((reflection_unit hb v).trans hv) hv


variable {A Q : Op E} {v : E}
theorem commute_action (h : A*B = B*A) (x : E) : A (B x) = B (A x) := by
  change (A*B) x = (B*A) x
  rw [h]

theorem anti_action (h : A*B = -(B*A)) (x : E) : A (B x) = -B (A x) := by
  change (A*B) x = -B (A x)
  rw [h]
  rfl

theorem unchanged (hn : Reflection N) (h : A*N = N*A) (v : E) :
    ev A (N v) = ev A v := by
  unfold ev
  rw [commute_action h,←hn.sym,reflection_apply hn]

theorem reversed (hn : Reflection N) (h : A*N = -(N*A)) (v : E) :
    ev A (N v) = -ev A v := by
  unfold ev
  rw [anti_action h,inner_neg_right,←hn.sym,reflection_apply hn]

theorem normalize_any (x : E) (h : x≠0) :
    ‖(‖x‖⁻¹ : ℝ) • x‖=1 := by
  have hh := norm_pos_iff.mpr h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (ne_of_gt hh)]


theorem zero_cross (ha : Reflection A) (hq : Reflection Q) (e : A*Q= -(Q*A)) (v : E) :
    ⟪v,A (Q v)⟫_ℝ=0 := by
  rw [ha.sym,inner_cancel ha hq e]

theorem anti_magnitude (ha : Reflection A) (hq : Reflection Q) (e : A*Q= -(Q*A))
    (hv : ‖v‖=1) (hm : |ev A v|≤ev Q v) : |ev A v|<1 := by
  have c := anti_bound ha hq e hv
  by_contra! le
  nlinarith [sq_abs (ev A v)]

#print axioms ev_smul
#print axioms ev_add
#print axioms squared_norm
#print axioms reflection_apply
#print axioms reflection_neg
#print axioms reflection_unit
#print axioms ev_le_one
#print axioms inner_cancel
#print axioms two_orthogonal
#print axioms anti_bound
#print axioms commute_action
#print axioms anti_action
#print axioms unchanged
#print axioms reversed
#print axioms normalize_any
#print axioms zero_cross
#print axioms anti_magnitude
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

noncomputable def leftRay (Q : Op E) (u : ℝ) (v : E) :=
  ((1+u)/2) • v + ((u-1)/2) • Q v

noncomputable def rightRay (Q : Op E) (u : ℝ) (v : E) :=
  ((Real.sqrt (1-u^2))/2) • (v+Q v)

theorem ev_combo (ha : symmetric A) (Q : Op E) (v : E) (x y : ℝ) :
    ev A (x • v + y • Q v)=
      x^2*ev A v + 2*x*y*⟪v,A (Q v)⟫_ℝ + y^2*ev A (Q v) := by
  rw [ev_add A ha,ev_smul,real_inner_smul_left]
  ring

theorem joint_score (ha : symmetric A) (Q : Op E) (v : E) (hu : u^2 ≤ 1) :
    ev A (leftRay Q u v) + ev A (rightRay Q u v) =
      (1+u)/2 * ev A v + (1-u)/2 * ev A (Q v) := by
  have add : ev A (v+Q v) = ev A v+2*⟪v,A (Q v)⟫_ℝ+ev A (Q v) := by
    simpa using ev_add A ha v (Q v) 1
  rw [leftRay,rightRay,ev_combo ha,ev_smul,add,div_pow (Real.sqrt (1-u^2)), 
    Real.sq_sqrt (sub_nonneg.mpr hu)]
  ring

theorem preserve (ha : symmetric A) (hq : Reflection Q) (e : A*Q=Q*A)
    (v : E) (hu : u^2≤1) :
    ev A (leftRay Q u v) + ev A (rightRay Q u v) = ev A v := by
  rw [joint_score ha _ _ hu,unchanged hq e]
  ring

theorem norm_ev (x : E) : ev (1:Op E) x=‖x‖^2 := real_inner_self_eq_norm_sq _

theorem preserve_mass (hq : Reflection Q) (v : E) (hu : u^2≤1) :
    ‖leftRay Q u v‖^2 + ‖rightRay Q u v‖^2 = ‖v‖^2 := by
  simp only [←norm_ev]
  exact preserve (fun _ _ => rfl) hq (by rw [one_mul,mul_one]) v hu

theorem anti_left (ha : Reflection A) (hq : Reflection Q) (e : A*Q= -(Q*A))
    (v : E) (u : ℝ) : ev A (leftRay Q u v) = u*ev A v := by
  rw [leftRay,ev_combo ha.sym,zero_cross ha hq e,reversed hq e]
  ring

theorem left_mass (hq : Reflection Q) (u : ℝ) (hv : ‖v‖=1) :
    ‖leftRay Q u v‖^2 = 1-(1-u^2)*(1+ev Q v)/2 := by
  rw [←norm_ev,leftRay,ev_combo (show symmetric (1:Op E) from fun _ _ => rfl),
    norm_ev,norm_ev,reflection_unit hq,hv]
  change _ + 2 * _ * _ * ev Q v + _=_
  ring

theorem preserve_profile (hp : 0<h.step) (hl : h.step<1) (N : ℕ)
    (ha : symmetric A) (hq : Reflection Q) (e : A*Q=Q*A)
    (v : E) (hu : u^2≤1) :
    profile h N (ev A v) (‖v‖^2) ≤
      profile h N (ev A (leftRay Q u v)) (‖leftRay Q u v‖^2)
     +profile h N (ev A (rightRay Q u v)) (‖rightRay Q u v‖^2) := by
  have p := profile_subadd hp hl N (ev A (leftRay Q u v)) (ev A (rightRay Q u v))
      (‖leftRay Q u v‖^2) (‖rightRay Q u v‖^2)
  rw [preserve ha hq e v hu,preserve_mass hq v hu] at p
  exact p

#print axioms ev_combo
#print axioms joint_score
#print axioms preserve
#print axioms norm_ev
#print axioms preserve_mass
#print axioms anti_left
#print axioms left_mass
#print axioms preserve_profile
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

noncomputable def merit (h : Mesh) (N : ℕ) (A : Op E) (v : E) :=
  profile h N (ev A v) (‖v‖^2)

theorem merit_nonneg (h : Mesh) (N : ℕ) (A : Op E) (v : E) : 0≤merit h N A v :=
  profile_pos _ _ _ _

theorem improves {j : ℕ} (hl : h.step<1) {m q : ℝ} (u0 : 0<u)
    (u1 : u<1) (hq : q≤1)
    (hat : 1-u < 1+q-(1+h.base+j*h.step)*|m|) :
    line h j |m| 1 < line h j |u*m| (1-(1-u^2)*(1+q)/2) := by
  have e : (1+h.base+j*h.step)*|m|<(1+q)*(1+u)/2 := by
    linarith [mul_nonneg (sub_nonneg.mpr hq) (sub_nonneg.mpr u1.le)]
  rw [abs_mul,abs_of_pos u0]
  unfold line
  apply mul_lt_mul_of_pos_left _ (line_pos_weight hl _)
  linarith [mul_lt_mul_of_pos_left e (sub_pos.mpr u1)]

theorem improvement_window (hp : 0<h.step) (hl : h.step<1)
    (ha : Reflection A) (hq : Reflection Q) (e : A*Q= -(Q*A)) (hv : ‖v‖=1)
    (pa : 0<merit h N A v) (highest : |ev A v|≤ev Q v) :
    ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<1 → 1-r<δ →
      merit h N A v < merit h N A (leftRay Q r v) + merit h N A (rightRay Q r v) := by
  have hh : |ev A v|^2 ≤ 1/2 := by
    nlinarith [sq_abs (ev A v),anti_bound ha hq e hv,
      (sq_le_sq₀ (abs_nonneg _) ((abs_nonneg _).trans highest)).mpr highest]
  have hx : h.base*|ev A v|<1 := by
    have est : (h.base*|ev A v|)^2 < 1 := by
      rw [mul_pow]
      linarith [mul_le_mul_of_nonneg_left hh (sq_nonneg h.base),h.short]
    nlinarith
  unfold merit at pa
  rw [hv,one_pow] at pa
  obtain ⟨j,hj,eq,f⟩ := active_line hp hl pa hx
  refine ⟨1+ev Q v-(1+h.base+j*h.step)*|ev A v|,by linarith,?_⟩
  intro r r0 r1 c
  refine lt_add_of_lt_of_nonneg ?_ (merit_nonneg _ _ _ _)
  unfold merit
  rw [hv,one_pow,eq,anti_left ha hq e,left_mass hq _ hv]
  apply lt_of_lt_of_le _ (profile_line h _ _ hj)
  exact improves hl r0 r1 ((le_abs_self _).trans (ev_le_one hq v hv)) c

theorem uniform_window (I : Finset ι) (g : ι → ℝ → Prop)
    (hn : I.Nonempty)
    (windows : ∀ i ∈ I, ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<1 → 1-r<δ → g i r) :
    ∃ r : ℝ, 0<r ∧ r<1 ∧ ∀ i ∈ I, g i r := by
  classical
  have all : ∀ i : ι, ∃ δ : ℝ, 0<δ ∧ (i ∈ I →
      ∀ r : ℝ, 0<r → r<1 → 1-r<δ → g i r) := by
    intro i
    by_cases hi : i∈I
    · obtain ⟨δ,d,c⟩ := windows i hi
      exact ⟨δ,d,fun _ => c⟩
    · exact ⟨1,one_pos,fun p => (hi p).elim⟩
  choose f hf applyf using all
  obtain ⟨k,hk,c⟩ := I.exists_min_image f hn
  let t := min (f k) 1
  have t0 : 0<t := lt_min (hf k) one_pos
  have t1 : t≤1 := min_le_right _ _
  refine ⟨1-t/2,by linarith,by linarith,?_⟩
  intro j hj
  exact applyf j hj _ (by linarith) (by linarith)
    (by linarith [show t≤f k from min_le_left _ _,c j hj])

#print axioms merit_nonneg
#print axioms improves
#print axioms improvement_window
#print axioms uniform_window
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

noncomputable def total (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (h : Mesh) (N : ℕ) (v : E) : ℝ :=
  ∑ i∈S, w i * merit h N (P i) v

def Best (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (h : Mesh) (N : ℕ) (v : E) : Prop :=
  ‖v‖=1 ∧ ∀ z, total P w S h N z ≤ total P w S h N v * ‖z‖^2

theorem merit_scale (A : Op E) (h : Mesh) (r : ℝ) (N : ℕ) (v : E) :
    merit h N A (r • v)=r^2*merit h N A v := by
  rw [merit,merit,ev_smul,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    profile_scale _ _ _ _ (sq_nonneg _)]

theorem total_scale (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (h : Mesh) (r : ℝ) (N : ℕ) (v : E) :
    total P w S h N (r • v)=r^2*total P w S h N v := by
  unfold total
  rw [mul_sum]
  apply sum_congr rfl
  intro i _
  rw [merit_scale,mul_left_comm]

theorem total_cont (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (h : Mesh) (N : ℕ) :
    Continuous (total P w S h N) := by
  unfold total
  apply continuous_finsetSum
  intro i _
  apply continuous_const.mul
  exact profile_cont (continuous_id.inner (𝕜:=ℝ) (P i).continuous)
    (continuous_norm.pow 2) h N

theorem achieves [FiniteDimensional ℝ E] (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (h : Mesh) (N : ℕ) (hv : ‖v‖=1) :
    ∃ y : E, Best P w S h N y := by
  let _ := FiniteDimensional.proper_real E
  have sphere : ∀ y : E, y∈Metric.sphere (0:E) 1 ↔ ‖y‖=1 := by intro y;simp
  obtain ⟨y,hy,hi⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    ⟨v,(sphere v).mpr hv⟩ (total_cont P w S h N).continuousOn
  refine ⟨y,(sphere y).mp hy,?_⟩
  intro z
  by_cases hz : z=0
  · have c := total_scale P w S h 0 N y
    simp only [zero_smul,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,zero_mul] at c
    simp [hz,c]
  have pos := norm_pos_iff.mpr hz
  have a := hi ((sphere _).mpr (normalize_any z hz))
  change total P w S h N (‖z‖⁻¹ • z) ≤ total P w S h N y at a
  rw [total_scale] at a
  field_simp at a
  linarith

theorem optimal_sum (best : Best P w S h N v) (hq : Reflection Q) (hu : u^2 ≤ 1) :
    total P w S h N (leftRay Q u v) + total P w S h N (rightRay Q u v)
       ≤ total P w S h N v := by
  refine (add_le_add (best.2 _) (best.2 _)).trans ?_
  rw [←mul_add,preserve_mass hq v hu,best.1,one_pow,mul_one]

#print axioms merit_scale
#print axioms total_scale
#print axioms total_cont
#print axioms achieves
#print axioms optimal_sum
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

noncomputable def active (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (h : Mesh) (N : ℕ) (v : E) : Finset ι := by
  classical
  exact S.filter fun i => 0<w i * merit h N (P i) v

noncomputable def rivals (P : ι → Op E) (T : Finset ι) (Q : Op E) : Finset ι := by
  classical
  exact T.filter fun i => P i * Q ≠ Q * P i

def compatible (P : ι → Op E) (T : Finset ι) :=
  ∀ i∈T, ∀ j∈T, P i * P j=P j * P i

theorem active_iff {i : ι} :
    i∈active P w S h N v ↔ i∈S ∧ 0<w i * merit h N (P i) v := by
  classical
  exact mem_filter

theorem rival_iff {i : ι} :
    i∈rivals P S Q ↔ i∈S ∧ P i*Q≠Q*P i := by
  classical
  exact mem_filter

theorem negate_rivals (P : ι → Op E) (S : Finset ι) (Q : Op E) :
    rivals P S (-Q) = rivals P S Q := by
  ext i
  rw [rival_iff,rival_iff,mul_neg,neg_mul]
  simp only [ne_eq,neg_inj]

theorem greatest_conflict (nc : ¬compatible P S) (v : E) :
    ∃ j∈S, (rivals P S (P j)).Nonempty ∧
      ∀ i∈rivals P S (P j), |ev (P i) v| ≤ |ev (P j) v| := by
  classical
  unfold compatible at nc
  push Not at nc
  obtain ⟨i,hi,j,hj,ne⟩ := nc
  let T := S.filter fun l => (rivals P S (P l)).Nonempty
  have t : j∈T := mem_filter.mpr ⟨hj,i,rival_iff.mpr ⟨hi,ne⟩⟩
  obtain ⟨a,ha,hm⟩ := T.exists_max_image (fun l => |ev (P l) v|) ⟨j,t⟩
  obtain ⟨aa,ab⟩ := mem_filter.mp ha
  refine ⟨a,aa,ab,?_⟩
  intro l hl
  obtain ⟨ls,le⟩ := rival_iff.mp hl
  exact hm l (mem_filter.mpr ⟨ls,a,rival_iff.mpr ⟨aa,Ne.symm le⟩⟩)

theorem orient_conflict (hr : related P) (nc : ¬compatible P S) (v : E) :
    ∃ Q : Op E, Reflection Q ∧ (rivals P S Q).Nonempty ∧
      ∀ i∈rivals P S Q, P i*Q= -(Q*P i) ∧ |ev (P i) v|≤ev Q v := by
  obtain ⟨j,_,nn,hi⟩ := greatest_conflict nc v
  by_cases e : 0≤ev (P j) v
  · refine ⟨P j,hr.1 j,nn,?_⟩
    intro i ai
    exact ⟨(hr.2 i j).resolve_left (rival_iff.mp ai).2,
      (hi i ai).trans_eq (abs_of_nonneg e)⟩
  · refine ⟨-P j,reflection_neg (hr.1 j),?_,?_⟩
    · rwa [negate_rivals]
    · rw [negate_rivals]
      intro i ai
      constructor
      · rw [mul_neg,neg_mul,(hr.2 i j).resolve_left (rival_iff.mp ai).2]
      · rw [show ev (-P j) v= -ev (P j) v by simp [ev]]
        exact (hi i ai).trans_eq (abs_of_neg (not_le.mp e))

#print axioms active_iff
#print axioms rival_iff
#print axioms negate_rivals
#print axioms greatest_conflict
#print axioms orient_conflict
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

theorem strict_total (hr : related P) (hw : ∀ i, 0≤w i) (hp : 0<h.step) (hl : h.step<1)
    (hv : ‖v‖=1) (hq : Reflection Q)
    (ex : (rivals P (active P w S h N v) Q).Nonempty)
    (anti : ∀ i∈rivals P (active P w S h N v) Q,
       P i*Q= -(Q*P i) ∧ |ev (P i) v| ≤ ev Q v) :
    ∃ r : ℝ, r^2 ≤ 1 ∧ total P w S h N v <
      total P w S h N (leftRay Q r v) + total P w S h N (rightRay Q r v) := by
  let T := active P w S h N v
  let I := rivals P T Q
  let g := fun (i : ι) (r : ℝ) =>
    merit h N (P i) v <
      merit h N (P i) (leftRay Q r v) + merit h N (P i) (rightRay Q r v)
  have inc : ∀ i∈I, ∃ δ : ℝ, 0<δ ∧ ∀ r : ℝ, 0<r → r<1 → 1-r<δ → g i r := by
    intro i hi
    have a := (active_iff.mp (rival_iff.mp hi).1).2
    exact improvement_window hp hl (hr.1 i) hq (anti i hi).1 hv
      (pos_of_mul_pos_right a (hw i)) (anti i hi).2
  obtain ⟨r,r0,r1,incr⟩ := uniform_window I g ex inc
  have r2 : r^2≤1 := by nlinarith
  refine ⟨r,r2,?_⟩
  unfold total
  rw [←sum_add_distrib]
  apply sum_lt_sum
  · intro i hi
    rw [←mul_add]
    by_cases a : 0<w i * merit h N (P i) v
    · apply mul_le_mul_of_nonneg_left _ (hw i)
      by_cases comm : P i*Q=Q*P i
      · exact preserve_profile hp hl N (hr.1 i).sym hq comm _ r2
      · exact (incr i (rival_iff.mpr ⟨active_iff.mpr ⟨hi,a⟩,comm⟩)).le
    · exact (not_lt.mp a).trans (mul_nonneg (hw i)
        (add_nonneg (merit_nonneg _ _ _ _) (merit_nonneg _ _ _ _)))
  · obtain ⟨i,hi⟩ := ex
    have a := active_iff.mp (rival_iff.mp hi).1
    refine ⟨i,a.1,?_⟩
    rw [←mul_add]
    exact mul_lt_mul_of_pos_left (incr i hi)
      (pos_of_mul_pos_left a.2 (merit_nonneg _ _ _ _))

theorem compatible_best (hr : related P) (hw : ∀ i, 0≤w i) (hp : 0<h.step) (hl : h.step<1)
    (best : Best P w S h N v) : compatible P (active P w S h N v) := by
  by_contra nc
  obtain ⟨Q,hq,ex,anti⟩ := orient_conflict hr nc v
  obtain ⟨r,r2,e⟩ := strict_total hr hw hp hl best.1 hq ex anti
  exact (optimal_sum best hq r2).not_gt e

theorem charge_active (hr : related P) (hw : ∀ i, 0≤w i) (hp : 0<h.step) (hl : h.step<1)
    (N : ℕ) (S : Finset ι) (hv : ‖v‖=1) :
    total P w S h N v ≤ ∑ i∈active P w S h N v, w i := by
  let T := active P w S h N v
  have eq : total P w T h N v = total P w S h N v := by
    apply sum_subset (fun _ hi => (active_iff.mp hi).1)
    intro i hi hk
    have a : ¬ 0<w i * merit h N (P i) v :=
      fun f => hk (active_iff.mpr ⟨hi,f⟩)
    exact (not_lt.mp a).antisymm (mul_nonneg (hw i) (merit_nonneg _ _ _ _))
  rw [←eq]
  apply sum_le_sum
  intro i _
  apply mul_le_of_le_one_right (hw i)
  rw [merit,hv,one_pow]
  exact profile_cap hp hl N (ev_le_one (hr.1 i) _ hv)

theorem affine_selection [FiniteDimensional ℝ E]
    (hr : related P) (hw : ∀ i, 0≤w i) (hp : 0<h.step) (hl : h.step<1)
    (N : ℕ) (S : Finset ι) (hv : ‖v‖=1) :
    ∃ T ⊆ S, compatible P T ∧ total P w S h N v ≤ ∑ i∈T, w i := by
  obtain ⟨z,best⟩ := achieves P w S h N hv
  refine ⟨active P w S h N z,fun _ hi => (active_iff.mp hi).1,
    compatible_best hr hw hp hl best,?_⟩
  have top := best.2 v
  rw [hv,one_pow,mul_one] at top
  exact top.trans (charge_active hr hw hp hl _ _ best.1)

#print axioms strict_total
#print axioms compatible_best
#print axioms charge_active
#print axioms affine_selection
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

theorem common_axis (hr : related P) (hc : compatible P S) (hv : ‖v‖=1) :
    ∃ z : E, ‖z‖=1 ∧ ∀ i∈S, P i z=z ∨ P i z= -z := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨v,hv,by simp⟩
  | @insert i S _ ih =>
    have p : i∈insert i S := mem_insert_self _ _
    obtain ⟨x,x1,c⟩ := ih (fun j hj k hk =>
      hc _ (mem_insert_of_mem hj) _ (mem_insert_of_mem hk))
    by_cases b : x+P i x=0
    · refine ⟨x,x1,?_⟩
      intro j ji
      rcases mem_insert.mp ji with rfl|a
      · exact Or.inr (eq_neg_of_add_eq_zero_left (by rw [add_comm]; exact b))
      exact c j a
    refine ⟨_,normalize_any _ b,?_⟩
    intro j ji
    rcases mem_insert.mp ji with rfl|a
    · left
      rw [map_smul,map_add,reflection_apply (hr.1 _),add_comm (P j x) x]
    · rw [map_smul,map_add,commute_action (hc _ ji _ p)]
      rcases c j a with g|g
      · exact Or.inl (by rw [g])
      · right
        rw [g,map_neg,←neg_add,smul_neg]

theorem axis_value (hv : ‖v‖=1) (ha : A v=v ∨ A v= -v) : |ev A v|=1 := by
  rcases ha with eq|eq <;> simp [ev,eq,hv]

theorem attain_subfamily (hr : related P) (hw : ∀ i, 0≤w i)
    (hp : 0<h.step) (hl : h.step<1) (N : ℕ) {T : Finset ι} (sub : T ⊆ S)
    (hc : compatible P T) (hv : ‖v‖=1) :
    ∃ z : E, ‖z‖=1 ∧ (∑ i∈T, w i) ≤ total P w S h N z := by
  obtain ⟨z,z1,eq⟩ := common_axis hr hc hv
  refine ⟨z,z1,?_⟩
  have good : (∑ i∈T, w i)=total P w T h N z := by
    unfold total
    apply sum_congr rfl
    intro i hi
    rw [merit,z1,one_pow,profile_at_one hp hl N (axis_value z1 (eq i hi)),mul_one]
  rw [good]
  exact sum_le_sum_of_subset_of_nonneg sub
    (fun i _ _ => mul_nonneg (hw i) (merit_nonneg _ _ _ _))

/-- Equality of the two maxima as identical sets of upper bounds. -/
theorem selection_identity [FiniteDimensional ℝ E] (hr : related P)
    (hw : ∀ i, 0≤w i) (hp : 0<h.step) (hl : h.step<1)
    (N : ℕ) (S : Finset ι) (hv : ‖v‖=1) (a : ℝ) :
    (∀ z : E, ‖z‖=1 → total P w S h N z ≤ a) ↔
    (∀ T ⊆ S, compatible P T → (∑ i∈T, w i) ≤ a) := by
  constructor
  · intro b T sub hc
    obtain ⟨z,hz,g⟩ := attain_subfamily hr hw hp hl N sub hc hv
    exact g.trans (b z hz)
  · intro b z hz
    obtain ⟨T,sub,hc,g⟩ := affine_selection hr hw hp hl N S hz
    exact g.trans (b T sub hc)

#print axioms common_axis
#print axioms axis_value
#print axioms attain_subfamily
#print axioms selection_identity
end ProbeChecks

namespace ProbeChecks
open Finset

variable {α ι : Type*}
abbrev Axis (α : Type*) := α → Fin 3

def agrees (D : Finset α) (c u : Axis α) : Prop :=
  ∀ a∈D, c a = u a

noncomputable def cylinder [Fintype α] [DecidableEq α] (D : Finset α) (c : Axis α) :
    Finset (Axis α) := by
  classical
  exact univ.filter fun u => agrees D c u

theorem cylinder_iff [Fintype α] [DecidableEq α] {D : Finset α} {c u : Axis α} :
    u∈cylinder D c ↔ agrees D c u := by
  classical
  simp [cylinder]

theorem cylinder_size [Fintype α] [DecidableEq α] (D : Finset α) (c : Axis α) :
    (cylinder D c).card * 3^D.card = (univ : Finset (Axis α)).card := by
  classical
  let B := ↥(Dᶜ)
  let f : ↥(cylinder D c) → Axis B := fun u a => u.val a.val
  let g : Axis B → ↥(cylinder D c) := fun x =>
    ⟨fun a => if t : a∈Dᶜ then x ⟨a,t⟩ else c a,
    cylinder_iff.mpr (by intro a ha; simp [ha])⟩
  have gf : Function.LeftInverse g f := by
    intro u
    apply Subtype.ext
    funext a
    by_cases ha : a∈D
    · have y := (cylinder_iff.mp u.property) a ha
      simp [g,ha,y]
    · simp [g,f,ha]
  have fg : Function.RightInverse g f := by
    intro x
    funext a
    have n : (a.val : α) ∉ D := mem_compl.mp a.property
    simp [f,g,n]
  have e := Fintype.card_congr (⟨f,g,gf,fg⟩ : ↥(cylinder D c) ≃ Axis B)
  simp only [B,Axis,Fintype.card_fun,Fintype.card_fin,Fintype.card_coe] at e
  rw [e,←pow_add,card_compl_add_card]
  simp [Axis]

theorem axis_hits [Fintype α] [DecidableEq α] (D : Finset α) (c : Axis α) {k : ℕ}
    (hk : D.card ≤ k) :
    ((univ : Finset (Axis α)).card : ℝ) ≤ 3^k * ((cylinder D c).card : ℝ) := by
  have p := cylinder_size D c
  rw [←p,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat,mul_comm]
  gcongr
  norm_num

noncomputable def selected (S : Finset ι) (D : ι → Finset α) (c : ι → Axis α)
    (u : Axis α) : Finset ι := by
  classical
  exact S.filter fun i => agrees (D i) (c i) u

theorem selected_iff {S : Finset ι} {D : ι → Finset α} {c : ι → Axis α}
    {u : Axis α} {i : ι} : i ∈ selected S D c u ↔ i ∈ S ∧ agrees (D i) (c i) u := by
  classical
  exact mem_filter

#print axioms cylinder_iff
#print axioms cylinder_size
#print axioms axis_hits
#print axioms selected_iff
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u : ℝ} {h : Mesh} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {D : ι → Op F} {α : Type*} [Fintype α] [DecidableEq α]
variable {k : ℕ} {L : ι → Finset α} {c : ι → Axis α}

theorem sum_all_axes (S : Finset ι) (L : ι → Finset α) (c : ι → Axis α) (w : ι → ℝ) :
    ∑ u : Axis α, ∑ i∈selected S L c u,w i =
      ∑ i∈S, ((cylinder (L i) (c i)).card:ℝ)*w i := by
  classical
  simp only [selected,sum_filter]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [←sum_filter]
  simp [cylinder]

theorem retention (hk : ∀ i∈S, (L i).card≤k) (hw : ∀ i, 0≤w i)
    {r : ℝ} (hc : ∀ u : Axis α, ∑ i∈selected S L c u, w i ≤ r) :
    ∑ i∈S, w i ≤ 3^k * r := by
  let t := ((univ : Finset (Axis α)).card:ℝ)
  have tp : 0<t := by
    apply Nat.cast_pos.mpr
    exact card_pos.mpr ⟨fun _ => 0,mem_univ _⟩
  apply le_of_mul_le_mul_left _ tp
  calc
    t*(∑ i∈S, w i) ≤ ∑ i∈S, 3^k*((cylinder (L i) (c i)).card:ℝ)*w i := by
      rw [mul_sum]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_right
        (axis_hits (L i) (c i) (hk i hi)) (hw i))
    _ = 3^k * (∑ u : Axis α, ∑ i∈selected S L c u, w i) := by
      rw [sum_all_axes,mul_sum]
      simp only [mul_assoc]
    _ ≤ 3^k * ∑ _u : Axis α, r := mul_le_mul_of_nonneg_left
      (sum_le_sum (fun u _ => hc u)) (by positivity)
    _ = t*(3^k*r) := by
      rw [sum_const,nsmul_eq_mul]
      unfold t
      ring

def AgreesOnOverlap (L : ι → Finset α) (c : ι → Axis α) (i j : ι) :=
  ∀ a∈L i, a∈L j → c i a = c j a

def Transfers (P : ι → Op E) (D : ι → Op F) (L : ι → Finset α) (c : ι → Axis α) :=
  ∀ i j, P i*P j=P j*P i → AgreesOnOverlap L c i j → D i*D j=D j*D i

omit [Fintype α] [DecidableEq α] in
theorem data_compatible (tr : Transfers P D L c) (hc : compatible P S) (u : Axis α) :
    compatible D (selected S L c u) := by
  intro i hi j hj
  obtain ⟨is_,ii⟩ := selected_iff.mp hi
  obtain ⟨js,jj⟩ := selected_iff.mp hj
  apply tr _ _ (hc _ is_ _ js)
  intro a ia ja
  exact (ii _ ia).trans (jj _ ja).symm

theorem exterior_selection [FiniteDimensional ℝ E]
    (hr : related P) (hw : ∀ i, 0≤w i) (hp : 0<h.step) (hl : h.step<1) (N : ℕ)
    (tr : Transfers P D L c) (hk : ∀ i∈S, (L i).card≤k)
    (hv : ‖v‖=1) {r : ℝ} (bound : ∀ T⊆S, compatible D T → (∑ i∈T,w i)≤r) :
    total P w S h N v ≤ 3^k*r := by
  obtain ⟨T,ts,co,hi⟩ := affine_selection hr hw hp hl N S hv
  refine hi.trans (retention (c:=c) (fun i hI => hk i (ts hI)) hw ?_)
  intro u
  exact bound _ (fun _ a => ts (selected_iff.mp a).1) (data_compatible tr co u)

#print axioms sum_all_axes
#print axioms retention
#print axioms data_compatible
#print axioms exterior_selection
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u h : ℝ} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {D : ι → Op F} {α : Type*} [Fintype α] [DecidableEq α]
variable {k : ℕ} {L : ι → Finset α} {c : ι → Axis α}

theorem pauli_line_width {m r b C : ℝ} (p : 0≤r) (z : 0≤b) (d : r≤b*|m|) :
    2*C*r-b ≤ C^2*r*|m| := by
  by_cases f : 0<b
  · apply le_of_mul_le_mul_left _ f
    nlinarith only [sq_nonneg (C*r-b),
      mul_le_mul_of_nonneg_left d (show 0≤C^2*r by positivity)]
  · have s := z.antisymm (not_lt.mp f)
    rw [←s,zero_mul] at d
    rw [←s,d.antisymm p]
    simp

theorem row_credit {m r b C : ℝ} (p : 0≤r) (z : 0≤b) (d : r≤b*|m|)
    (hl : h<1) (c0 : 0<C) (grid : 1+N*h=C) :
    (1-h)^N*((C^2+2*C)*r-(1+C)*b) ≤ C^2*r*profile (plain h) N m 1 := by
  apply le_trans _ (mul_le_mul_of_nonneg_left
    (profile_line (plain h) m 1 (le_refl N)) (show 0≤C^2*r by positivity))
  simp only [line,plain,div_one]
  rw [show (1:ℝ)+1+N*h=1+C by linarith,mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (pow_pos (sub_pos.mpr hl) N).le
  linarith only [mul_le_mul_of_nonneg_left (pauli_line_width p z d (C:=C))
    (show 0≤1+C by positivity)]

theorem combine_credit {R B q a C Y : ℝ} (z : 0≤Y)
    (bound : a-q≤R) (cap : B≤C*q) (c0 : 0<C) :
    C*Y*((2+C)*a-(3+2*C)*q) ≤ Y*((C^2+2*C)*R-(1+C)*B) := by
  rw [mul_comm C Y,mul_assoc]
  apply mul_le_mul_of_nonneg_left _ z
  linarith only [mul_le_mul_of_nonneg_left bound (show 0≤C^2+2*C by positivity),
    mul_le_mul_of_nonneg_left cap (show 0≤1+C by positivity)]

theorem credit_sum (P : ι → Op E) (S : Finset ι) {r b : ι → ℝ} {q a C : ℝ}
    (w0 : ∀ i, 0≤w i) (r0 : ∀ i, 0≤r i) (b0 : ∀ i, 0≤b i)
    (d : ∀ i∈S, r i≤b i*|ev (P i) v|)
    (bound : a-q≤∑ i∈S,w i*r i) (cap : (∑ i∈S,w i*b i)≤C*q)
    (hv : ‖v‖=1) (hl : h<1) (c0 : 0<C) (grid : 1+N*h=C) :
    C*(1-h)^N*((2+C)*a-(3+2*C)*q) ≤
      C^2*total P (fun i => w i*r i) S (plain h) N v := by
  refine le_trans (combine_credit (pow_pos (sub_pos.mpr hl) N).le bound cap c0) ?_
  unfold total
  rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [merit,hv,one_pow]
  linarith only [mul_le_mul_of_nonneg_left
    (row_credit (r0 i) (b0 i) (d i hi) hl c0 grid) (w0 i)]

theorem ratio_end {q a C Z W : ℝ} (c0 : 0<C) (z0 : 0<Z) (w0 : 0<W)
    (bound : C*Z*((2+C)*a-(3+2*C)*q) ≤ C^2*(W*(q-a/2))) :
    (1/2 + Z/(2*(C*W+(3+2*C)*Z)))*a ≤ q := by
  have x : 0<C*W+(3+2*C)*Z := by positivity
  field_simp
  apply le_of_mul_le_mul_left _ c0
  linarith

theorem relative_bound [FiniteDimensional ℝ E] {r b : ι → ℝ} {q a C : ℝ}
    (hr : related P) (hp : 0<h) (hl : h<1)
    (tr : Transfers P D L c) (hk : ∀ i∈S, (L i).card≤k)
    (w0 : ∀ i, 0≤w i) (r0 : ∀ i, 0≤r i) (b0 : ∀ i, 0≤b i)
    (d : ∀ i∈S, r i≤b i*|ev (P i) v|)
    (bound : a-q≤∑ i∈S,w i*r i) (cap : (∑ i∈S,w i*b i)≤C*q)
    (hv : ‖v‖=1) (c0 : 0<C) (grid : 1+N*h=C)
    (extract : ∀ T⊆S, compatible D T → (∑ i∈T,w i*r i)≤q-a/2) :
    (1/2 + (1-h)^N/(2*(C*3^k+(3+2*C)*(1-h)^N)))*a ≤ q := by
  have up := exterior_selection (h:=plain h) hr (w:=fun i => w i*r i)
    (fun i => mul_nonneg (w0 i) (r0 i)) hp hl N tr hk hv extract
  have low := credit_sum P S w0 r0 b0 d bound cap hv hl c0 grid
  exact ratio_end c0 (pow_pos (sub_pos.mpr hl) N) (by positivity)
    (low.trans (mul_le_mul_of_nonneg_left up (sq_nonneg _)))

#print axioms pauli_line_width
#print axioms row_credit
#print axioms combine_credit
#print axioms credit_sum
#print axioms ratio_end
#print axioms relative_bound
end ProbeChecks

namespace ProbeChecks
open Finset

open MeasureTheory
noncomputable def fine : Mesh := ⟨7/5,1/32,by norm_num, by norm_num⟩

noncomputable def averageIntegrand (u v z : ℝ) :=
  profile fine 49 (max u (v*z)) 1

theorem integrand_cont (u v : ℝ) : Continuous (averageIntegrand u v) :=
  profile_cont (continuous_const.max (continuous_const.mul continuous_id))
    continuous_const fine 49

theorem minorize {x u v z : ℝ} (j : ℕ) (hj : j ≤ 49) (le : x ≤ max u (v*z)) :
    line fine j x 1 ≤ averageIntegrand u v z := by
  apply le_trans _ (profile_line fine (max u (v*z)) 1 hj)
  unfold line
  apply mul_le_mul_of_nonneg_left _ (line_pos_weight
    (show fine.step<1 by norm_num [fine]) _).le
  refine sub_le_sub ?_ le_rfl
  apply mul_le_mul_of_nonneg_left (le.trans (le_abs_self _))
  unfold fine
  positivity

theorem average_small (u v : ℝ) (a : ℝ) (ha : 0≤a) :
    a*line fine 49 u 1 ≤ ∫ z in (0:ℝ)..a, averageIntegrand u v z := by
  have t := intervalIntegral.integral_mono_on (μ:=volume) ha
    (continuous_const.intervalIntegrable _ _) ((integrand_cont u v).intervalIntegrable _ _)
    (fun z _ => minorize 49 le_rfl (le_max_left u (v*z)))
  simpa [intervalIntegral.integral_const,smul_eq_mul] using t

theorem integrate_line (v a b : ℝ) (j : ℕ) :
    (∫ z in a..b, line fine j (v*z) 1) =
      (b-a)*line fine j (v*((b+a)/2)) 1 := by
  have hc : Continuous (fun z : ℝ => (1+fine.base+j*fine.step)*(v*z)) :=
    continuous_const.mul (continuous_const.mul continuous_id)
  simp only [line]
  rw [intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
    (hc.intervalIntegrable _ _) (continuous_const.intervalIntegrable _ _),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_const_mul,integral_id,
    intervalIntegral.integral_const,smul_eq_mul]
  ring

theorem average_large (u v a b : ℝ) (j : ℕ) (hj : j≤49) (ab : a≤b) :
    (b-a)*line fine j (v*((b+a)/2)) 1 ≤ ∫ z in a..b, averageIntegrand u v z := by
  rw [←integrate_line]
  apply intervalIntegral.integral_mono_on ab _
    ((integrand_cont u v).intervalIntegrable _ _)
  · exact fun z _ => minorize j hj (le_max_right _ _)
  · apply Continuous.intervalIntegrable
    unfold line
    fun_prop

theorem average_pieces (u v a b : ℝ) (a0 : 0≤a) (ab : a≤b) (b1 : b≤1) :
    a*line fine 49 u 1 + (b-a)*line fine 35 (v*((b+a)/2)) 1 +
       (1-b)*line fine 16 (v*((1+b)/2)) 1 ≤ ∫ z in (0:ℝ)..1, averageIntegrand u v z := by
  have x := add_le_add (add_le_add (average_small u v a a0)
    (average_large u v a b 35 (by decide) ab)) (average_large u v b 1 16 (by decide) b1)
  have c := integrand_cont u v
  rw [intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _),
    intervalIntegral.integral_add_adjacent_intervals
    (c.intervalIntegrable _ _) (c.intervalIntegrable _ _)] at x
  exact x

#print axioms integrand_cont
#print axioms minorize
#print axioms average_small
#print axioms integrate_line
#print axioms average_large
#print axioms average_pieces
end ProbeChecks

namespace ProbeChecks
open Finset

open MeasureTheory
noncomputable def sphereMean (u v : ℝ) :=
  ∫ z in (0:ℝ)..1, averageIntegrand u v z

theorem averaged_line {u v : ℝ} (hu : 0≤u) (hv : 0≤v) :
    3478/10000*(u+v)-2258/10000 ≤ sphereMean u v := by
  have p := average_pieces u v (587/1000) (1587/2000)
    (by norm_num) (by norm_num) (by norm_num)
  unfold sphereMean
  refine le_trans ?_ p
  norm_num [line,fine]
  linarith

theorem tangent_form {u v r b : ℝ} (hu : 0≤u) (hv : 0≤v)
    (pr : 0≤r) (pb : 0≤b) (cap : r≤b*(u+v)) :
    (2*(3478/10000)*(11/12)-2258/10000)*r - (3478/10000)*(11/12)^2*b ≤
      r*sphereMean u v := by
  have x : 2*(11/12)*r-(11/12)^2*b ≤ r*(u+v) := by
    by_cases z : 0<b
    · apply le_of_mul_le_mul_left _ z
      linarith only [sq_nonneg (r-(11/12)*b),mul_le_mul_of_nonneg_left cap pr]
    · have e := (not_lt.mp z).antisymm pb
      rw [e,zero_mul] at cap
      rw [e,cap.antisymm pr]
      norm_num
  linarith only [x,mul_le_mul_of_nonneg_left (averaged_line hu hv) pr]

theorem one_site_ratio {a q R μ G : ℝ} (ap : 0≤a) (r : R≤a/2)
    (m : μ≤q) (kept : a-R+G≤q)
    (lineBound : (2*(3478/10000)*(11/12)-2258/10000)*R -
      (3478/10000)*(11/12)^2*μ ≤ G) : 273/500*a≤q := by
  linarith only [ap,r,m,kept,lineBound]

theorem one_site_list {ι : Type*} (S : Finset ι) {u v r b w : ι → ℝ}
    {a q : ℝ} (ap : 0≤a)
    (u0 : ∀ i∈S,0≤u i) (v0 : ∀ i∈S,0≤v i)
    (r0 : ∀ i∈S,0≤r i) (b0 : ∀ i∈S,0≤b i)
    (w0 : ∀ i∈S,0≤w i) (c : ∀ i∈S,r i≤b i*(u i+v i))
    (bound : (∑ i∈S,w i*r i)≤a/2)
    (cap : (∑ i∈S,w i*b i)≤q)
    (keep : a-(∑ i∈S,w i*r i)+(∑ i∈S,w i*r i*sphereMean (u i) (v i)) ≤ q) :
    273/500*a ≤ q := by
  apply one_site_ratio ap bound cap keep
  rw [mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_le_sum
  intro i hi
  linarith only [mul_le_mul_of_nonneg_left (tangent_form (u0 i hi) (v0 i hi)
    (r0 i hi) (b0 i hi) (c i hi)) (w0 i hi)]

#print axioms averaged_line
#print axioms tangent_form
#print axioms one_site_ratio
#print axioms one_site_list
end ProbeChecks

namespace ProbeChecks
open Finset

variable {s α v C : ℝ} {h : ℕ}

theorem tape_comparison (sa : 0≤s) (sb : s≤1-α*v) (a : 0≤α) (dv : 0≤v)
    (h : ℕ) :
    s^h*(1+(h:ℝ)*α*v) ≤ 1 := by
  induction h with
  | zero => simp
  | succ h ih =>
    have q := mul_nonneg a dv
    let u := 1+(h:ℝ)*α*v
    have u1 : 1≤u := by
      unfold u
      exact le_add_of_nonneg_right (by positivity)
    have c : s*(u+α*v) ≤ u := by
      have uh : 1 ≤ u+α*v := by linarith
      linarith [mul_le_mul_of_nonneg_right sb (show 0≤u+α*v by linarith),
        mul_le_mul_of_nonneg_left uh q]
    rw [pow_succ,mul_assoc]
    refine le_trans ?_ ih
    apply mul_le_mul_of_nonneg_left _ (pow_nonneg sa h)
    push_cast
    unfold u at c
    linarith

theorem repeated_pass (sa : 0≤s) (sb : s≤1-α*v) (a : 0≤α) (dv : 0≤v)
    (count : C ≤ (h:ℝ)*α) : s^h*(1+C*v) ≤ 1 := by
  exact le_trans (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right count dv)) (pow_nonneg sa h))
    (tape_comparison sa sb a dv h)

theorem batch_bound (sa : 0≤s) (sb : s≤1-α*v) (a : 0≤α) (dv : 1/32≤v)
    (count : 96 ≤ (h:ℝ)*α) : s^h≤1/4 := by
  have e := repeated_pass sa sb a (by linarith) count
  linarith [mul_le_mul_of_nonneg_left dv (pow_nonneg sa h)]

theorem walk_bound (sa : 0≤s) (sb : s≤1/4) {a K : ℝ} (pa : 0≤a) (gap : a≤1/4)
    (hk : K≤2^h) (hk0 : 0<K) :
    s*(s+a)^h ≤ 1/(4*K) := by
  have u : (s+a)^h ≤ (1/2)^h :=
    pow_le_pow_left₀ (by linarith) (by linarith) _
  refine le_trans (mul_le_mul sb u (by positivity) (by norm_num)) ?_
  rw [div_pow,one_pow,div_mul_div_comm,one_mul]
  exact one_div_le_one_div_of_le (by positivity) (by linarith)

theorem append_pass (sa : 0≤s) (sb : s*(1+C*v)≤1) {p : ℝ} (pc : p≤1)
    (dv : 0≤v) (cp : 0≤C) :
    s*p*(1+C*v)≤1 := by
  exact le_trans (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right sa pc)
    (by positivity)) sb

theorem old_printer {q b : ℝ} (p : 0≤s) (d : 0≤v) (suspect : b≤q+4*v)
    (pass : s*(1+16*v)≤1) :
    s*b≤max q (1/4) := by
  have c := le_max_right q (1/4)
  have up : b ≤ max q (1/4)*(1+16*v) := by
    linarith [le_max_left q (1/4),mul_le_mul_of_nonneg_right c d]
  linarith [mul_le_mul_of_nonneg_left up p,
    mul_le_mul_of_nonneg_left pass (show 0≤max q (1/4) by linarith)]

#print axioms tape_comparison
#print axioms repeated_pass
#print axioms batch_bound
#print axioms walk_bound
#print axioms append_pass
#print axioms old_printer
end ProbeChecks

namespace ProbeChecks
open Finset

variable {p n u U μ D η K v L e : ℝ}

theorem wrong_copy (d : 0<D) (w : 0<n) (kk : 0<K)
    (eq : U=K*μ) (ceiling : 0≤u) (size : D*u≤n*U)
    (suppress : η≤1/(4*K)) : η*(u/n)≤μ/(4*D) := by
  refine le_trans (mul_le_mul_of_nonneg_right suppress (div_nonneg ceiling w.le)) ?_
  rw [eq] at size
  field_simp
  linarith

theorem all_bad (um : 0<μ) (kk : 0<K) (eq : U=K*μ)
    (suppress : η≤1/(4*K)) : η*U≤μ/4 := by
  rw [eq]
  apply le_trans (mul_le_mul_of_nonneg_right suppress (by positivity))
  field_simp
  exact le_rfl

theorem close_tags (d : 0<D) (um : 0<μ) (w : n≤L*D*v)
    (price : e≤n*(μ/(4*D))) : e≤L*μ*v/4 := by
  refine le_trans (price.trans (mul_le_mul_of_nonneg_right w (by positivity))) ?_
  field_simp
  exact le_rfl

theorem damaged_tags (d : 0<D) (um : 0<μ) (pL : 0<L) (pv : 0≤v)
    (far : e≤μ/4)
    (near : v≤1/(32*L) → ∃ n : ℝ, n≤L*D*v ∧ e≤n*(μ/(4*D))) :
    e ≤ 8*L*μ*v := by
  by_cases z : v≤1/(32*L)
  · obtain ⟨m,a,b⟩ := near z
    have c := close_tags d um a b
    linarith [show 0≤L*μ*v by positivity]
  · have g := (div_lt_iff₀ (by positivity : 0<32*L)).mp (not_le.mp z)
    linarith [mul_lt_mul_of_pos_right g um]

theorem distance_error {x a s : ℝ} (um : 0<μ) (p : 0≤s)
    (src : x≤a+8*L*μ*v) (tape : s*(1+16*L*v)≤1) :
    s*x ≤ s*a+(1-s)*μ/2 := by
  linarith only [mul_le_mul_of_nonneg_left src p, mul_le_mul_of_nonneg_right tape um.le]

theorem global_charge {x a s : ℝ} (d : 0<D) (um : 0<μ) (pL : 0<L) (pv : 0≤v)
    (far : x-a≤μ/4)
    (near : v≤1/(32*L) → ∃ n : ℝ, n≤L*D*v ∧ x-a≤n*(μ/(4*D)))
    (p : 0≤s) (tape : s*(1+16*L*v)≤1) :
    s*x ≤ s*a+(1-s)*μ/2 := by
  exact distance_error um p (by linarith [damaged_tags d um pL pv far near]) tape

#print axioms wrong_copy
#print axioms all_bad
#print axioms close_tags
#print axioms damaged_tags
#print axioms distance_error
#print axioms global_charge
end ProbeChecks

namespace ProbeChecks
open Finset

variable {μ s q a x t k N α δ : ℝ}

theorem reference_recovery (um : 0<μ) (s1 : s≤1) (ref : μ≤t)
    (bound : s*x≤s*a+(1-s)*μ/2) : s*x≤s*a+(1-s)*t := by
  exact bound.trans (add_le_add le_rfl
    (by linarith [mul_le_mul_of_nonneg_left ref (sub_nonneg.mpr s1),
      mul_nonneg (sub_nonneg.mpr s1) um.le]))

theorem deficit (cap : a≤q) (ref : μ≤q) (ps : 0≤s) (s1 : s≤1)
    (bound : s*x≤s*a+(1-s)*μ/2) :
    (1-s)*q/2 ≤ q-s*x := by
  linarith [mul_le_mul_of_nonneg_left ref (sub_nonneg.mpr s1),
     mul_le_mul_of_nonneg_left cap ps]

theorem normalized_deficit (cap : a≤q) (ref : μ≤q) (ps : 0≤s) (s1 : s≤1)
    (bound : s*x≤s*a+(1-s)*μ/2) (rate : α*δ≤1-s) (q0 : 0<q) :
    α*δ ≤ 2*(q-s*x)/q := by
  rw [le_div_iff₀ q0]
  linarith only [deficit cap ref ps s1 bound,mul_le_mul_of_nonneg_right rate q0.le]

theorem gap_junk (cap : a≤q) (ref : μ≤q) (ps : 0≤s) (s1 : s≤1)
    (bound : s*x≤s*a+(1-s)*μ/2) (rate : α*δ≤1-s) (q0 : 0<q)
    (a0 : 0<α) (bit : 1/N ≤ δ) : s*x ≤ q-α*q/(2*N) := by
  have z := normalized_deficit cap ref ps s1 bound rate q0
  have t := le_trans (mul_le_mul_of_nonneg_left bit a0.le) z
  rw [le_div_iff₀ q0] at t
  rw [show α*q/(2*N) = α*(1/N)*q/2 by ring]
  linarith

theorem distance_certificate {ι : Type*} (I : Finset ι) (w d value : ι → ℝ)
    (w0 : ∀ i∈I,0≤w i) (sumw : ∑ i∈I,w i=1)
    (qa : 0<q) (pa : 0<α) (block : ∀ i∈I,α*d i≤2*(q-value i)/q) :
    (∑ i∈I,w i*d i)≤2*(q-∑ i∈I,w i*value i)/(α*q) := by
  have t : ∑ i∈I,(w i*d i)*(α*q) ≤ ∑ i∈I,2*(w i*q-w i*value i) := by
    apply sum_le_sum
    intro i hi
    have h := (le_div_iff₀ qa).mp (block i hi)
    linarith only [mul_le_mul_of_nonneg_left h (w0 i hi)]
  rw [←sum_mul,←mul_sum,sum_sub_distrib,←sum_mul,sumw,one_mul] at t
  exact (le_div_iff₀ (by positivity)).mpr t

theorem average_flip {ι : Type*} (I : Finset ι) (mass cost : ι → ℝ)
    (one : ∑ i∈I,mass i=q)
    (width : ∀ i∈I, cost i ≤ k*mass i) :
    (∑ i∈I,cost i) ≤ k*q := by
  rw [←one,mul_sum]
  exact sum_le_sum width

theorem some_flip {ι : Type*} (I : Finset ι) (ne : I.Nonempty) (loss : ι → ℝ)
    (bound : (∑ i∈I,loss i) ≤ k*q) :
    ∃ i∈I, q*(1-k/I.card) ≤ q-loss i := by
  obtain ⟨i,hi,h⟩ := I.exists_min_image loss ne
  refine ⟨i,hi,?_⟩
  have u := (sum_le_sum (fun j hj => h j hj)).trans bound
  rw [sum_const,nsmul_eq_mul] at u
  have p : 0<(I.card:ℝ) := Nat.cast_pos.mpr (card_pos.mpr ne)
  field_simp
  linarith

#print axioms reference_recovery
#print axioms deficit
#print axioms normalized_deficit
#print axioms gap_junk
#print axioms distance_certificate
#print axioms average_flip
#print axioms some_flip
end ProbeChecks

namespace ProbeChecks
open Finset

variable {ι κ : Type*} {T : Finset ι} {w f : ι → ℝ}
theorem per_address {g : ι → ℝ}
    (ws : (∑ i∈T,w i)=1) (wn : ∀ i∈T, 0<w i)
    (cap : ∀ i∈T,g i≤1) (perfect : (∑ i∈T,w i*g i)=1) :
    ∀ i∈T,g i=1 := by
  intro j hj
  apply le_antisymm (cap _ hj)
  by_contra! x
  have a : (∑ i∈T,w i*g i) < ∑ i∈T,w i := by
    refine sum_lt_sum (fun i hi => mul_le_of_le_one_right (wn i hi).le (cap i hi))
      ⟨j,hj,?_⟩
    exact mul_lt_of_lt_one_right (wn j hj) x
  linarith

theorem trace_floor {p : ℝ} (wn : ∀ i∈T,0≤w i)
    (ws : (∑ i∈T,w i)=1) (lower : ∀ i∈T,p≤f i) :
    p ≤ ∑ i∈T,w i*f i := by
  calc
    p = (∑ i∈T,w i)*p := by rw [ws,one_mul]
    _ ≤ ∑ i∈T,w i*f i := by
      rw [sum_mul]
      exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (lower i hi) (wn i hi))

theorem onehot_width {m k : ℕ}
    (wn : ∀ i∈T,0≤w i) (ws : (∑ i∈T,w i)=1) (hc : 0<m)
    (trace : ∀ i∈T,1/(2:ℝ)^k≤f i)
    (exact_max : (∑ i∈T,w i*f i)≤1/m) : m≤2^k := by
  have z := (trace_floor wn ws trace).trans exact_max
  have s := (one_div_le_one_div (by positivity : 0<(2:ℝ)^k)
    (by positivity : 0<(m:ℝ))).mp z
  exact_mod_cast s

theorem onehot_attain {m : ℕ} (z : Fin m) :
    ∑ i : Fin m, (1:ℝ)/m * (if i=z then 1 else 0)=1/m := by
  simp

theorem corrupted_gain {m q t : ℝ} (large : 4*q+3≤m)
    (cap : 0≤q) (tiny : t≤1) :
    (1+t)/m < (1-q/m)*((2+t)/m) := by
  have p : 0<m := by linarith
  field_simp
  linarith [mul_le_mul_of_nonneg_left tiny cap]

#print axioms per_address
#print axioms trace_floor
#print axioms onehot_width
#print axioms onehot_attain
#print axioms corrupted_gain
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

variable {P : ι → Op E} {T : Finset ι}
def antiList (P : ι → Op E) (T : Finset ι) : Prop :=
  (∀ i∈T, Reflection (P i)) ∧ ∀ i∈T,∀ j∈T, i≠j → P i * P j= -(P j * P i)

noncomputable def pencil (P : ι → Op E) (T : Finset ι) (c : ι → ℝ) : Op E :=
  ∑ i∈T, c i • P i

theorem anti_subset {U : Finset ι} (a : antiList P T) (s : U⊆T) :
    antiList P U :=
  ⟨fun _ hi => a.1 _ (s hi),fun i hi j hj => a.2 i (s hi) j (s hj)⟩

theorem pencil_sym (a : antiList P T) (c : ι → ℝ) : symmetric (pencil P T c) := by
  intro x y
  simp only [pencil,sum_apply,inner_sum,sum_inner,smul_apply,real_inner_smul_left,
    real_inner_smul_right]
  exact sum_congr rfl (fun i hi => by rw [(a.1 i hi).sym])

theorem pencil_action (P : ι → Op E) (T : Finset ι) (c : ι → ℝ) (x : E) :
    pencil P T c x = ∑ i∈T, c i • P i x := by
  simp only [pencil,sum_apply,smul_apply]

theorem pencil_norm (a : antiList P T) (c : ι → ℝ) (x : E) :
    ‖pencil P T c x‖^2 = (∑ i∈T,c i^2)*‖x‖^2 := by
  rw [pencil_action,←real_inner_self_eq_norm_sq,sum_inner,sum_mul]
  apply sum_congr rfl
  intro i hi
  rw [inner_sum,sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq,
      reflection_unit (a.1 i hi)]
    ring
  · intro j hj ne
    rw [real_inner_smul_left,real_inner_smul_right,inner_cancel
      (a.1 i hi) (a.1 j hj) (a.2 i hi j hj (Ne.symm ne)),mul_zero,mul_zero]

theorem sign_reversal [DecidableEq ι] (a : antiList P T) (c : ι → ℝ) (S : Finset ι) (x : E) :
    ‖pencil P T c x - (2:ℝ) • pencil P (T∩S) c x‖^2 =
      (∑ i∈T,c i^2)*‖x‖^2 := by
  classical
  let d := fun i => if i∈S then -c i else c i
  have e : pencil P T c x - (2:ℝ) • pencil P (T∩S) c x = pencil P T d x := by
    rw [pencil_action,pencil_action,pencil_action,←filter_mem_eq_inter,
      sum_filter,smul_sum,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold d
    by_cases he : i∈S <;> simp [he,two_smul]
  rw [e,pencil_norm a]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold d
  split_ifs <;> ring

theorem erased_bound [DecidableEq ι] (a : antiList P T) (c : ι → ℝ)
    {j : ι} (hj : j∈T) (x : E) :
    ‖pencil P T c x - c j • P j x‖^2 =
      ((∑ i∈T,c i^2)-c j^2)*‖x‖^2 := by
  have e : pencil P T c x - c j • P j x = pencil P (T.erase j) c x := by
    rw [pencil_action,pencil_action,sub_eq_iff_eq_add]
    exact (sum_erase_add _ _ hj).symm
  rw [e,pencil_norm (anti_subset a (erase_subset _ _)),sum_erase_eq_sub hj]

#print axioms anti_subset
#print axioms pencil_sym
#print axioms pencil_action
#print axioms pencil_norm
#print axioms sign_reversal
#print axioms erased_bound
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

variable {P : ι → Op E} {T : Finset ι} {c : ι → ℝ} {ρ u η l : ℝ}

theorem residual_gap (ru : u≤ρ) (cap : ρ≤1)
    (e0 : 0≤η) (positive : η≤1-ρ+u) :
    ρ^2-u^2 ≤ (1-η^2/2)^2 := by
  have h := (sq_le_sq₀ e0 (e0.trans positive)).mpr positive
  nlinarith [mul_nonneg (sub_nonneg.mpr cap) (sub_nonneg.mpr ru),
    sq_nonneg (η^2)]

theorem signed_norm_bound {x z : E} (p : 0≤l)
    (bound : ‖z‖^2≤l^2*‖x‖^2) : |⟪x,z⟫_ℝ|≤l*‖x‖^2 := by
  have b : ‖z‖≤l*‖x‖ := by
    apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
    rwa [mul_pow]
  refine le_trans (abs_real_inner_le_norm _ _) ?_
  linarith only [mul_le_mul_of_nonneg_left b (norm_nonneg x)]

noncomputable def baseMass (x y : E) : ℝ := (‖x‖^2+‖y‖^2)/2
noncomputable def corr (A : Op E) (x y : E) : ℝ := (ev A x-ev A y)/2

theorem weighted_residual [DecidableEq ι] (hs : antiList P T) {j : ι} (hj : j∈T)
    (p : 0≤1-l) (res : (∑ i∈T,c i^2)-c j^2≤(1-l)^2)
    (x y : E) :
    baseMass x y + corr (pencil P T c) x y - (2-l)*baseMass x y ≤
      c j*corr (P j) x y := by
  have d : ∀ z : E, |ev (pencil P T c) z-c j*ev (P j) z|≤(1-l)*‖z‖^2 := by
    intro z
    have b := signed_norm_bound p ((erased_bound hs c hj z).le.trans
      (mul_le_mul_of_nonneg_right res (sq_nonneg _)))
    rw [inner_sub_right,real_inner_smul_right] at b
    exact b
  unfold baseMass corr
  linarith only [(abs_le.mp (d x)).2,(abs_le.mp (d y)).1]

theorem extras_fit [DecidableEq ι] (hs : antiList P T) (z : (∑ i∈T,c i^2)≤1)
    (S : Finset ι) (x y : E) :
    (baseMass x y + corr (pencil P T c) x y)/2 ≤
      baseMass x y + corr (pencil P (T∩S) c) x y := by
  have d : ∀ u : E, |ev (pencil P T c) u-2*ev (pencil P (T∩S) c) u|≤‖u‖^2 := by
    intro v
    have c1 : (∑ i∈T,c i^2)≤ (1:ℝ)^2 := by simpa using z
    have a := signed_norm_bound zero_le_one ((sign_reversal hs c S v).le.trans
      (mul_le_mul_of_nonneg_right c1 (sq_nonneg _)))
    rw [inner_sub_right,real_inner_smul_right,one_mul] at a
    exact a
  unfold baseMass corr
  linarith only [(abs_le.mp (d x)).2,(abs_le.mp (d y)).1]

#print axioms residual_gap
#print axioms signed_norm_bound
#print axioms weighted_residual
#print axioms extras_fit
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {A Q : Op E} {v : E} {u h : ℝ} {N : ℕ}
variable {P : ι → Op E} {S : Finset ι} {w : ι → ℝ}

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
variable {D : ι → Op F} {α : Type*} [Fintype α] [DecidableEq α]
variable {k : ℕ} {L : ι → Finset α} {c : ι → Axis α}

theorem residual_comparison {R B q a l C Z W : ℝ} (c0 : 0<C) (z0 : 0<Z) (w0 : 0<W)
    (_lp : 0<l) (l1 : l≤1) (small : a-(2-l)*q≤R) (size : B≤l*C*q)
    (upper : Z*((C^2+2*C)*R-(1+C)*B)≤C^2*(W*(q-a/2))) :
    (1/2+Z*l/(2*(C*W+Z*(2*C+4-l))))*a ≤ q := by
  have d : 0<C*W+Z*(2*C+4-l) :=
    add_pos (by positivity) (mul_pos z0 (by linarith))
  have lower : Z*((C^2+2*C)*(a-(2-l)*q)-(1+C)*(l*C*q)) ≤ C^2*(W*(q-a/2)) := by
    refine le_trans ?_ upper
    apply mul_le_mul_of_nonneg_left _ z0.le
    exact sub_le_sub (mul_le_mul_of_nonneg_left small (by positivity))
      (mul_le_mul_of_nonneg_left size (by positivity))
  field_simp
  apply le_of_mul_le_mul_left _ c0
  linarith only [lower]

theorem menu_bound [FiniteDimensional ℝ E] {r b : ι → ℝ} {q a C l : ℝ}
    (hr : related P) (hp : 0<h) (hl : h<1)
    (tr : Transfers P D L c) (hk : ∀ i∈S, (L i).card≤k)
    (w0 : ∀ i, 0≤w i) (r0 : ∀ i, 0≤r i) (b0 : ∀ i, 0≤b i)
    (data : ∀ i∈S, r i≤b i*|ev (P i) v|)
    (pl : 0<l) (sl : l≤1)
    (bound : a-(2-l)*q≤∑ i∈S,w i*r i) (cap : (∑ i∈S,w i*b i)≤l*C*q)
    (hv : ‖v‖=1) (c0 : 0<C) (grid : 1+N*h=C)
    (extract : ∀ T⊆S, compatible D T → (∑ i∈T,w i*r i)≤q-a/2) :
    (1/2+(1-h)^N*l/(2*(C*3^k+(1-h)^N*(2*C+4-l))))*a ≤ q := by
  have up := exterior_selection (h:=plain h) hr (w:=fun i => w i*r i)
    (fun i => mul_nonneg (w0 i) (r0 i)) hp hl N tr hk hv extract
  apply residual_comparison c0 (pow_pos (sub_pos.mpr hl) N) (by positivity)
    pl sl bound cap
  refine le_trans ?_ (mul_le_mul_of_nonneg_left up (sq_nonneg _))
  unfold total
  rw [mul_sum,mul_sum,←sum_sub_distrib,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  rw [merit,hv,one_pow]
  linarith only [mul_le_mul_of_nonneg_left
    (row_credit (r0 i) (b0 i) (data i hi) hl c0 grid) (w0 i)]

theorem small_menu {ρ u : ℝ} (h : 1/3≤ρ^2) (h0 : 0≤ρ) (cap : ρ≤1)
    (u0 : 0≤u) (_le : u≤ρ) :
    let p := 4/(3*(1+ρ^2))
    0<p ∧ p≤1 ∧ 2/3≤p*(1+ρ)/2 ∧ 1/3≤p*(1+u)/2 ∧
      p*(1+u)/2≤1/3+2/3*(1-ρ+u) := by
  dsimp
  have g := mul_nonneg (sub_nonneg.mpr cap) h0
  have z : 0<1+ρ^2 := by positivity
  refine ⟨by positivity,?_,?_,?_,?_⟩
  · field_simp;linarith
  · field_simp;linarith
  · field_simp;linarith
  · field_simp
    nlinarith [mul_nonneg (sq_nonneg ρ) (show 0≤1-ρ+u by linarith),
      sq_nonneg (1-ρ)]

#print axioms residual_comparison
#print axioms menu_bound
#print axioms small_menu
end ProbeChecks

namespace ProbeChecks
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem same_coefficient {S : Finset ι} {c : ι → ℝ}
    (upper : ∀ i∈S,∀ j∈S, c j≤c i) {i : ι} (hi : i∈S) :
    ∀ j∈S,c j=c i := by
  intro j hj
  exact (upper i hi j hj).antisymm (upper j hj i hi)

theorem bessel_equal {S : Finset ι} (Q : ι → E) (x : E) {t : ℝ}
    (ortho : ∀ i∈S, ∀ j∈S, i≠j → ⟪Q i,Q j⟫_ℝ=0)
    (unit : ∀ i∈S,‖Q i‖=1) (response : ∀ i∈S,⟪x,Q i⟫_ℝ=t) :
    (S.card:ℝ)*t^2 ≤ ‖x‖^2 := by
  classical
  let v := ∑ i∈S,Q i
  have uv : ⟪x,v⟫_ℝ=S.card*t := by
    unfold v
    rw [inner_sum]
    exact (sum_congr rfl response).trans (by rw [sum_const,nsmul_eq_mul])
  have n : ‖v‖^2=(S.card:ℝ) := by
    unfold v
    rw [←real_inner_self_eq_norm_sq,sum_inner]
    have f : ∀ i∈S, ⟪Q i,∑ j∈S,Q j⟫_ℝ=1 := by
      intro i hi
      rw [inner_sum,sum_eq_single_of_mem i hi
        (fun j hj ne => ortho i hi j hj (Ne.symm ne)),real_inner_self_eq_norm_sq,
        unit _ hi,one_pow]
    exact (sum_congr rfl f).trans (by rw [sum_const,nsmul_eq_mul,mul_one])
  have c := sq_nonneg ‖x-t • v‖
  rw [norm_sub_sq_real,real_inner_smul_right,uv,norm_smul,Real.norm_eq_abs,
    mul_pow,sq_abs,n] at c
  linarith

theorem aligned_weight {S : Finset ι} {c : ι → ℝ} (Q : ι → E) (x : E)
    (upper : ∀ i∈S,∀ j∈S, c j≤c i) (pos : ∀ i∈S,0<c i)
    (ortho : ∀ i∈S, ∀ j∈S, i≠j → ⟪Q i,Q j⟫_ℝ=0)
    (unit : ∀ i∈S,‖Q i‖=1) (response : ∀ i∈S,⟪x,Q i⟫_ℝ=c i)
    (cost : ∀ i∈S,‖x‖^2≤c i) : (∑ i∈S,c i)≤1 := by
  rcases S.eq_empty_or_nonempty with e|⟨i,hi⟩
  · simp [e]
  have g := same_coefficient upper hi
  have h := (bessel_equal Q x ortho unit
    (fun j hj => (response j hj).trans (g j hj))).trans (cost i hi)
  have f : (∑ j∈S,c j) = ∑ _j∈S,c i := sum_congr rfl g
  rw [f,sum_const,nsmul_eq_mul]
  apply le_of_mul_le_mul_right _ (pos i hi)
  linarith

#print axioms same_coefficient
#print axioms bessel_equal
#print axioms aligned_weight
end ProbeChecks

namespace ProbeChecks
open Finset

theorem conditional_penalty {a b c g f : ℝ}
    (bp : 0≤b) (fp : 0≤f) (cc : 0≤c)
    (moment : (g-c)^2 ≤ 2*b*f) (ge : g≤a) :
    -Real.sqrt (2*b*f) ≤ a := by
  have h := Real.sq_sqrt (show 0≤2*b*f by positivity)
  have hp := Real.sqrt_nonneg (2*b*f)
  have z : |g-c|≤Real.sqrt (2*b*f) :=
    (sq_le_sq₀ (abs_nonneg _) hp).mp (by rw [sq_abs,h];exact moment)
  linarith [neg_le_abs (g-c)]

theorem combined_errors {ι : Type*} (S : Finset ι) {f b w : ι → ℝ}
    (hb : ∀ i∈S,0≤b i) (hf : ∀ i∈S,0≤f i) (hw : ∀ i∈S,0≤w i) :
    (∑ i∈S,w i*Real.sqrt (2*b i*f i))^2 ≤
      2*(∑ i∈S,w i*b i)*(∑ i∈S,w i*f i) := by
  let y := fun i => Real.sqrt (2*w i*b i)
  let z := fun i => Real.sqrt (w i*f i)
  have d : ∀ i∈S,w i*Real.sqrt (2*b i*f i)=y i*z i := by
    intro i hi
    have wu := hw i hi
    have bu := hb i hi
    have fu := hf i hi
    unfold y z
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,mul_pow,Real.sq_sqrt (by positivity),Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by positivity)]
    ring
  have m : (∑ i∈S,y i^2) = 2*(∑ i∈S,w i*b i) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i hi
    have p := hw i hi
    have q := hb i hi
    unfold y
    rw [Real.sq_sqrt (by positivity),mul_assoc]
  have n : (∑ i∈S,z i^2) = (∑ i∈S,w i*f i) :=
    sum_congr rfl (fun i hi => Real.sq_sqrt (mul_nonneg (hw i hi) (hf i hi)))
  have g := sum_mul_sq_le_sq_mul_sq S y z
  rw [m,n] at g
  rwa [sum_congr rfl d]

theorem aligned_gain {x t C : ℝ} (tx : 0≤x) 
    (p : 0<t) (pt : t≤1) (c0 : 1≤C)
    (bound : t*(1-(2*C+3)*x) ≤ x+2*Real.sqrt ((1+x)*x))
    (ct : C*t≤1) : t^2/16 < x := by
  by_contra! h
  have h1 : x≤1/16 := by nlinarith
  have h2 : (2*C+3)*x ≤ 5/16 := by
    have g := mul_le_mul_of_nonneg_left h (show 0≤2*C+3 by linarith)
    linarith [mul_le_mul_of_nonneg_right ct p.le,mul_le_mul_of_nonneg_right pt p.le]
  have h3 : Real.sqrt ((1+x)*x) ≤ 9/32*t := by
    apply (sq_le_sq₀ (Real.sqrt_nonneg _) (by positivity)).mp
    rw [Real.sq_sqrt (by positivity)]
    linarith [mul_le_mul_of_nonneg_right h1 tx,sq_nonneg t]
  linarith [mul_le_mul_of_nonneg_left h2 p.le,mul_le_mul_of_nonneg_right pt p.le]

#print axioms conditional_penalty
#print axioms combined_errors
#print axioms aligned_gain
end ProbeChecks

namespace ProbeChecks
open Finset

theorem conditional_dual (x y z : ℝ) :
    ((x+3*y)*(1+z)+(x-3*y)*(1-z))/2=x+3*y*z := by ring

theorem conditional_second (x y z : ℝ) :
    ((x+3*y)^2*(1+z)+(x-3*y)^2*(1-z))/2=x^2+9*y^2+6*x*y*z := by ring

theorem basis_average (x a b c u v w : ℝ) :
    ((x+3*a)^2*(1+u)+(x-3*a)^2*(1-u)+
    (x+3*b)^2*(1+v)+(x-3*b)^2*(1-v)+
    (x+3*c)^2*(1+w)+(x-3*c)^2*(1-w))/6 =
      x^2+3*(a^2+b^2+c^2)+2*x*(a*u+b*v+c*w) := by ring

theorem triple_defect (a b c u v w : ℝ) :
    (a^2+b^2+c^2)*(u^2+v^2+w^2)-(a*u+b*v+c*w)^2 =
    (a*v-b*u)^2+(b*w-c*v)^2+(c*u-a*w)^2 := by ring

theorem sharp_second {x z d : ℝ} (_p : 0≤d) (cross : z^2≤d) :
    x^2+3*d+2*x*z ≤ (2+Real.sqrt 2)*(x^2+d) := by
  let e := Real.sqrt 2
  have q : e^2=2 := Real.sq_sqrt (by norm_num)
  have j : 1<e := by nlinarith [show 0≤e from Real.sqrt_nonneg 2]
  change _ ≤ (2+e)*_
  apply le_of_mul_le_mul_left _ (show 0<1+e by linarith)
  linarith only [sq_nonneg ((1+e)*x-z),cross,show e^2*d=2*d by rw [q]]

theorem sphere_step (x a b c u v w : ℝ) (hh : u^2+v^2+w^2≤1) :
    ((x+3*a)^2*(1+u)+(x-3*a)^2*(1-u)+(x+3*b)^2*(1+v)+(x-3*b)^2*(1-v)+
      (x+3*c)^2*(1+w)+(x-3*c)^2*(1-w))/6 ≤
      (2+Real.sqrt 2)*(x^2+(a^2+b^2+c^2)) := by
  rw [basis_average]
  have p : 0≤a^2+b^2+c^2 := by positivity
  apply sharp_second p
  linarith only [triple_defect a b c u v w, mul_le_mul_of_nonneg_left hh p,
     sq_nonneg (a*v-b*u),sq_nonneg (b*w-c*v),sq_nonneg (c*u-a*w)]

theorem tensor_cost {k : ℕ} {a d : ℝ} (l : a≤(2+Real.sqrt 2)^k*d) (p : d≤2^k) :
    a ≤ (4+2*Real.sqrt 2)^k := by
  rw [show 4+2*Real.sqrt 2=(2+Real.sqrt 2)*2 by ring,mul_pow]
  exact l.trans (mul_le_mul_of_nonneg_left p (by positivity))

#print axioms conditional_dual
#print axioms conditional_second
#print axioms basis_average
#print axioms triple_defect
#print axioms sharp_second
#print axioms sphere_step
#print axioms tensor_cost
end ProbeChecks

namespace ProbeChecks
open Finset

theorem axis_good_mass {a g h : ℝ} (a0 : 2/3≤a)
    (p : a≤1/2+g/2) (q : h/1024≤1/6144) :
    1/6≤g-h := by linarith

theorem available_ray {ι : Type*} (S : Finset ι)
    {w p q : ι → ℝ} {u : ℝ} (hw : ∀ i∈S,0≤w i)
    (zero : ∀ i∈S,0≤q i) (up : 0≤u)
    (budget : (∑ i∈S,w i)*u ≤ 1/4)
    (good : 1/2 ≤ ∑ i∈S,w i*p i)
    (bad : (∑ i∈S,w i*q i)≤1/1024) :
    ∃ i∈S, u≤p i ∧ q i≤p i/128 := by
  by_contra nc
  have b : (∑ i∈S,w i*p i)≤(∑ i∈S,w i)*u+128*(∑ i∈S,w i*q i) := by
    rw [sum_mul,mul_sum,←sum_add_distrib]
    apply sum_le_sum
    intro i hi
    rw [mul_left_comm (128:ℝ),←mul_add]
    apply mul_le_mul_of_nonneg_left _ (hw i hi)
    by_cases c : u≤p i
    · have t : ¬q i≤p i/128 := fun x => nc ⟨i,hi,c,x⟩
      linarith
    · linarith [zero i hi]
  linarith

theorem rounded_ratio {p q x y u : ℝ} (p0 : u≤p) (s : q≤p/128)
    (ep : p-u/64≤x) (eq : y≤q+u/64) :
    63*u/64≤x ∧ y≤x/42 := by
  constructor <;> linarith

theorem certification_mass {x y u bad : ℝ} (p : 63*u/64≤x)
    (q : y≤x/42) (cost : bad/8≤y) (up : 0≤u) :
    u/2≤x+y-bad := by linarith

theorem high_conditional {x y : ℝ} (u : 8*y≤x+y) :
    3/4*(x+y)≤x-y := by linarith

theorem cannot_conflict {x y : ℝ} (xx : 3/4≤|x|) (yy : 3/4≤|y|) :
    1 < x^2+y^2 := by
  nlinarith [sq_abs x,sq_abs y]

theorem price_mixture {p β a g f : ℝ} (coeff : (1-β)*p=β) (mass : a=g+f) :
    (1-β)*(a/2+p*g/2)+β*(g/2+f-1/12)=a/2+β*(a/2-1/12) := by
  subst a
  linarith only [congrArg (fun z => z*g) coeff]

theorem beta_choice {p : ℝ} (hp : 0<p) :
    (1-p/(1+p))*p=p/(1+p) := by
  field_simp
  ring

#print axioms axis_good_mass
#print axioms available_ray
#print axioms rounded_ratio
#print axioms certification_mass
#print axioms high_conditional
#print axioms cannot_conflict
#print axioms price_mixture
#print axioms beta_choice
end ProbeChecks

namespace ProbeChecks
open Finset

variable {a q R δ x C η b r w F S : ℝ}

theorem retained_positive {ι : Type*} [DecidableEq ι] (I T : Finset ι) (u z v p : ι → ℝ)
    (keep : ∀ i∈I, i∈T → p i=u i)
    (weak : ∀ i∈I, p i=z i ∨ p i=u i)
    (price : ∀ i∈I,0≤v i) :
    let pos := fun i => v i*max 0 (u i-z i)
    (∑ i∈I,v i*u i) - (∑ i∈I,pos i) + (∑ i∈I.filter (· ∈ T),pos i) ≤
      ∑ i∈I,v i*p i := by
  classical
  dsimp
  rw [sum_filter,←sum_sub_distrib,←sum_add_distrib]
  apply sum_le_sum
  intro i hi
  by_cases h : i∈T
  · rw [ite_eq_left h,keep i hi h,sub_add_cancel]
  rw [ite_eq_right h,add_zero]
  have g := mul_le_mul_of_nonneg_left (le_max_left 0 (u i-z i)) (price i hi)
  have k := mul_le_mul_of_nonneg_left (le_max_right 0 (u i-z i)) (price i hi)
  rcases weak i hi with f|f <;> rw [f] <;> linarith

theorem sharpened_ratio (cp : 0<C) (ep : 0<η) (wp : 0<w)
    (loss : R≤a/2) (budget : η*(C+2)≤C*w)
    (retained : a-R+δ≤q)
    (selected : η*((C+2)*R-(1+C)*q)≤C*w*δ) :
    (1/2+η/(2*(C*w+(1+C)*η)))*a≤q := by
  have p : 0<C*w+(1+C)*η := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left retained (mul_nonneg cp.le wp.le),selected,
    mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr budget)]

theorem moment_credit (cp : 0<C) (r0 : 0≤r) (b0 : 0≤b)
    (eta : 0≤η) (s : η*((1+C)*r-C*b)≤w*b*F)
    (zero : b=0 → r=0) :
    η*((C+2)*r-(1+C)*b)≤w*r*F := by
  by_cases p : 0<b
  · apply le_of_mul_le_mul_left _ p
    linarith only [mul_le_mul_of_nonneg_left s r0,
      mul_nonneg (mul_nonneg eta (show 0≤1+C by linarith)) (sq_nonneg (r-b))]
  have eq := (not_lt.mp p).antisymm b0
  rw [zero eq,eq]
  simp

theorem moment_ratio (cp : 0<C) (ep : 0<η) (wp : 0<w)
    (loss : R≤a/2) (budget : η*(C+2)≤w)
    (retained : a-R+δ≤q)
    (selected : η*((C+2)*R-(1+C)*q)≤w*δ) :
    (1/2+η/(2*(w+(1+C)*η)))*a≤q := by
  have p : 0<w+(1+C)*η := by positivity
  field_simp
  linarith only [mul_le_mul_of_nonneg_left retained wp.le,selected,
    mul_le_mul_of_nonneg_left loss (sub_nonneg.mpr budget)]

#print axioms retained_positive
#print axioms sharpened_ratio
#print axioms moment_credit
#print axioms moment_ratio
end ProbeChecks

namespace ProbeChecks
open Finset

theorem pure_mass {ι : Type*} (I : Finset ι) (f : ι → ℝ)
    {d : ℝ} (d1 : 1≤d) (card : (I.card:ℝ)=d^2-1)
    (purity : ∑ i∈I,(f i)^2≤d-1) :
    1+(∑ i∈I,|f i|)≤1+(d-1)*Real.sqrt (d+1) := by
  have p : 0≤d-1 := by linarith
  have a := sum_mul_sq_le_sq_mul_sq I (fun _ => (1:ℝ)) (fun i => |f i|)
  simp only [one_mul,one_pow,sum_const,nsmul_eq_mul,mul_one,sq_abs] at a
  apply add_le_add le_rfl
  apply (sq_le_sq₀ (sum_nonneg (fun _ _ => abs_nonneg _)) (by positivity)).mp
  rw [mul_pow,Real.sq_sqrt (by linarith)]
  refine a.trans ?_
  refine le_trans (mul_le_mul_of_nonneg_left purity (Nat.cast_nonneg _)) ?_
  rw [card]
  exact le_of_eq (by ring)

theorem tracial_abs {ι κ : Type*} (I : Finset ι) (T : Finset κ)
    (w : ι → ℝ) (A : ι → κ → ℝ) (C : ℝ)
    (cap : ∀ i∈I, ∑ j∈T, |A i j|≤C) :
    (∑ j∈T, |∑ i∈I,w i*A i j|) ≤ C*(∑ i∈I, |w i|) := by
  refine le_trans (sum_le_sum (fun j _ => abs_sum_le_sum_abs _ I)) ?_
  rw [sum_comm,mul_sum]
  apply sum_le_sum
  intro i hi
  simp only [abs_mul]
  rw [←mul_sum,mul_comm C]
  exact mul_le_mul_of_nonneg_left (cap i hi) (abs_nonneg _)

theorem coefficient_witness {ι : Type*} (T : Finset ι)
    (f m : ι → ℝ) (ne : T.Nonempty) :
    ∃ j∈T, max 0 (∑ i∈T,f i*m i) ≤ (∑ i∈T, |f i|)*|m j| := by
  obtain ⟨j,hj,h⟩ := T.exists_max_image (fun i => |m i|) ne
  refine ⟨j,hj,max_le (by positivity) ?_⟩
  rw [sum_mul]
  apply sum_le_sum
  intro i hi
  apply le_trans (le_abs_self _)
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (h i hi) (abs_nonneg _)

#print axioms pure_mass
#print axioms tracial_abs
#print axioms coefficient_witness
end ProbeChecks

