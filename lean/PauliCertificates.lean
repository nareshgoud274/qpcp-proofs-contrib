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
namespace PauliPrices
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

theorem constant_coeff (a c : ℝ) (h : ∀ t : ℝ, t*(a+t*c)≥0) : a=0 := by
  have key := h (-a/(|c|+1))
  by_contra ne
  have q : 0<a^2 := sq_pos_of_ne_zero ne
  have pos : 0<(|c|+1)^2 := by positivity
  have z := mul_nonneg key pos.le
  field_simp at z
  nlinarith [mul_nonneg q.le (sub_nonneg.mpr (le_abs_self c))]


structure Reflection (A : Op E) : Prop where
  sym : symmetric A
  sq : A * A = 1

def related (P : ι → Op E) : Prop :=
  (∀ i, Reflection (P i)) ∧ (∀ i j, P i * P j = P j * P i ∨ P i * P j = -(P j * P i))

noncomputable def kappa : ℝ := Real.sqrt 2 - 1

theorem sqrt_two : (Real.sqrt 2)^2 = 2 := Real.sq_sqrt (by norm_num)

theorem kappa_pos : 0 < kappa := by
  unfold kappa
  nlinarith [sqrt_two,Real.sqrt_nonneg 2]

theorem kappa_eq : kappa^2 + 2*kappa = 1 := by
  unfold kappa
  linarith [sqrt_two]

theorem kappa_small : kappa < 1/2 := by
  nlinarith [kappa_eq]

theorem pivot_bound {m q : ℝ} (hm : m ≤ q) (h : m^2 + q^2 ≤ 1) :
    m ≤ kappa*(1+q) := by
  have h0 : 0 ≤ 1 + q := by nlinarith [sq_nonneg m]
  have k := kappa_eq
  by_cases ht : q ≤ (1+kappa)/2
  · have b := mul_nonneg (show 0≤1-kappa by linarith [kappa_small])
      (sub_nonneg.mpr ht)
    linarith
  have z : 0≤m ∨ m≤0 := le_total _ _
  rcases z with z|z
  · have j : m ≤ (1+kappa)/2 := by
      nlinarith [show 0≤kappa by exact kappa_pos.le]
    linarith [mul_nonneg kappa_pos.le (sub_nonneg.mpr (not_le.mp ht).le)]
  · exact z.trans (mul_nonneg kappa_pos.le h0)

theorem pivot_attained :
    (1 + kappa) / 2 = kappa * (1+(1+kappa)/2) := by linarith [kappa_eq]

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

#print axioms ev_smul
#print axioms ev_add
#print axioms squared_norm
#print axioms constant_coeff
#print axioms sqrt_two
#print axioms kappa_pos
#print axioms kappa_eq
#print axioms kappa_small
#print axioms pivot_bound
#print axioms pivot_attained
#print axioms reflection_apply
#print axioms reflection_neg
#print axioms reflection_unit
#print axioms ev_le_one
end PauliPrices


namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

noncomputable def weighted (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) : Op E :=
  ∑ i ∈ S, w i • P i

theorem weight_inner (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (u v : E) :
    ⟪u,weighted P w S v⟫_ℝ = ∑ i ∈ S, w i * ⟪u,P i v⟫_ℝ := by
  simp only [weighted,sum_apply,smul_apply,
    inner_sum,real_inner_smul_right]

theorem weight_ev (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (v : E) :
    ev (weighted P w S) v = ∑ i ∈ S, w i * ev (P i) v := weight_inner P w S v v

theorem weight_sym {P : ι → Op E} (hr : related P) (w : ι → ℝ) (S : Finset ι) :
    symmetric (weighted P w S) := by
  intro x y
  rw [real_inner_comm y (weighted P w S x),weight_inner,weight_inner]
  apply sum_congr rfl
  intro i _
  rw [(hr.1 i).sym,real_inner_comm]

def AtTop (A : Op E) (v : E) : Prop :=
  ‖v‖=1 ∧ ∀ z, ev A z ≤ ev A v * ‖z‖^2

theorem exists_top [FiniteDimensional ℝ E] (A : Op E) (v : E) (hu : ‖v‖=1) :
    ∃ y, AtTop A y := by
  let _ := FiniteDimensional.proper_real E
  have cont : Continuous (ev A) := continuous_id.inner (𝕜:=ℝ) A.continuous
  have sphere : ∀ y : E, y∈Metric.sphere (0:E) 1 ↔ ‖y‖=1 := by intro y;simp
  obtain ⟨y,hy,h⟩ := (isCompact_sphere (0:E) 1).exists_isMaxOn
    ⟨v,(sphere v).mpr hu⟩ cont.continuousOn
  refine ⟨y,(sphere y).mp hy,?_⟩
  intro z
  by_cases hz : z=0
  · simp [hz,ev]
  have pos := norm_pos_iff.mpr hz
  have a : ‖(‖z‖⁻¹ : ℝ) • z‖=1 := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (ne_of_gt pos)]
  have b := h ((sphere _).mpr a)
  change ev A (‖z‖⁻¹ • z) ≤ ev A y at b
  rw [ev_smul] at b
  field_simp at b
  linarith

theorem top_inner {A : Op E} {v : E} (h : AtTop A v) (ha : symmetric A) (z : E) :
    ⟪v,A z⟫_ℝ=ev A v*⟪v,z⟫_ℝ := by
  have all : ∀ t : ℝ, t*((2*(ev A v*⟪v,z⟫_ℝ-⟪v,A z⟫_ℝ))+
      t*(ev A v*‖z‖^2-ev A z))≥0 := by
    intro t
    have a := h.2 (v+t • z)
    rw [ev_add A ha,squared_norm,h.1] at a
    linarith
  linarith [constant_coeff _ _ all]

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

#print axioms weight_inner
#print axioms weight_ev
#print axioms weight_sym
#print axioms exists_top
#print axioms top_inner
#print axioms inner_cancel
#print axioms two_orthogonal
#print axioms anti_bound
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

variable {A B N : Op E} {v : E}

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

theorem conjugate_ev (hn : Reflection N) (v : E) (A : Op E) :
    ev A (N v) = ev (N*A*N) v := by
  change ⟪N v,A (N v)⟫_ℝ=⟪v,N (A (N v))⟫_ℝ
  rw [hn.sym]

theorem annihilated (hn : Reflection N) (h : A*N = -(N*A))
    (hv : N v=v ∨ N v= -v) : ev A v = 0 := by
  have a := reversed hn h v
  rcases hv with hv|hv
  · rw [hv] at a
    linarith
  · rw [hv,show ev A (-v) = ev A v by simp [ev]] at a
    linarith

theorem normalize_any (x : E) (h : x≠0) :
    ‖(‖x‖⁻¹ : ℝ) • x‖=1 := by
  have hh := norm_pos_iff.mpr h
  rw [norm_smul,Real.norm_eq_abs,abs_of_pos (by positivity),inv_mul_cancel₀ (ne_of_gt hh)]

theorem norm_times_ev (x : E) (h : x≠0) (A : Op E) :
    ‖x‖^2 * ev A (‖x‖⁻¹ • x) = ev A x := by
  have hx := norm_pos_iff.mpr h
  rw [ev_smul]
  field_simp

theorem projected_drop (hn : Reflection N) (hs : symmetric A)
    (h : AtTop A v) (hq : 0≤ev N v) :
    ∃ y : E, ‖y‖=1 ∧ N y=y ∧
      2*(1+ev N v)*(ev A v-ev A y)=ev A v-ev A (N v) ∧
      y = ‖v+N v‖⁻¹ • (v+N v) := by
  have n : ‖v+N v‖^2 = 2*(1+ev N v) := by
    rw [norm_add_sq_real,reflection_unit hn,h.1]
    unfold ev
    ring
  have nz : v+N v ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at n
    linarith
  refine ⟨‖v+N v‖⁻¹ • (v+N v),normalize_any _ nz,?_,?_,rfl⟩
  · rw [map_smul,map_add,reflection_apply hn,add_comm v]
  · have e := norm_times_ev _ nz A
    rw [n] at e
    have f := ev_add A hs v (N v) 1
    rw [one_smul,top_inner h hs] at f
    change ev A (v+N v) = ev A v+2*1*(ev A v*ev N v)+1^2*ev A (N v) at f
    linarith

theorem pick_sign (h : Reflection A) (v : E) :
    ∃ N : Op E, (N=A ∨ N= -A) ∧ Reflection N ∧ ev N v=|ev A v| := by
  rcases le_total 0 (ev A v) with ha|ha
  · exact ⟨A,Or.inl rfl,h,(abs_of_nonneg ha).symm⟩
  · exact ⟨-A,Or.inr rfl,reflection_neg h,by rw [abs_of_nonpos ha];simp [ev]⟩

theorem commute_sign (h : N=B ∨ N= -B) (e : A*B=B*A) : A*N=N*A := by
  rcases h with h|h <;> rw [h]
  · exact e
  · rw [mul_neg,neg_mul,e]

theorem anti_sign (h : N=B ∨ N= -B) (e : A*B= -(B*A)) : A*N= -(N*A) := by
  rcases h with h|h <;> rw [h]
  · exact e
  · rw [mul_neg,neg_mul,e]

#print axioms commute_action
#print axioms anti_action
#print axioms unchanged
#print axioms reversed
#print axioms conjugate_ev
#print axioms annihilated
#print axioms normalize_any
#print axioms norm_times_ev
#print axioms projected_drop
#print axioms pick_sign
#print axioms commute_sign
#print axioms anti_sign
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

def Aligned (A : Op E) (x : E) : Prop := A x = x ∨ A x = -x

def Together (P : ι → Op E) (S : Finset ι) : Prop :=
  ∀ i ∈ S, ∀ j ∈ S, P i*P j=P j*P i

def Covers (P : ι → Op E) (S T : Finset ι) : Prop :=
  T⊆S ∧ Together P T ∧ ∀ i ∈ S, i∉T → ∃ j ∈ T, P i*P j ≠ P j*P i

theorem aligned_sign (h : N=B ∨ N= -B) (hv : N v = v) : Aligned B v := by
  rcases h with h|h
  · rw [h] at hv
    exact Or.inl hv
  · rw [h,neg_apply] at hv
    exact Or.inr (neg_eq_iff_eq_neg.mp hv)

theorem preserve_signed {y : E} (he : y=‖v+N v‖⁻¹ • (v+N v))
    (hb : B*N=N*B) (hv : Aligned B v) : Aligned B y := by
  rw [he]
  unfold Aligned
  rw [map_smul,map_add,commute_action hb]
  rcases hv with h|h
  · left
    rw [h]
  · right
    rw [h,map_neg,←neg_add,smul_neg]

theorem commute_weight (w : ι → ℝ) (h : ∀ i ∈ S, P i * B = B * P i) :
    weighted P w S * B = B * weighted P w S := by
  unfold weighted
  rw [sum_mul,mul_sum]
  apply sum_congr rfl
  intro i hi
  rw [smul_mul_assoc,mul_smul_comm,h i hi]

theorem impose_sign (hs : symmetric A) (hb : Reflection B)
    (h : A*B=B*A) (ht : AtTop A v) :
    ∃ y, AtTop A y ∧ Aligned B y ∧ ∀ C : Op E, C*B=B*C → Aligned C v → Aligned C y := by
  obtain ⟨N,hN,hr,he⟩ := pick_sign hb v
  have hp : 0≤ev N v := he.symm ▸ abs_nonneg _
  obtain ⟨y,hy,hf,hc,hj⟩ := projected_drop hr hs ht hp
  rw [unchanged hr (commute_sign hN h),sub_self] at hc
  have u := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by positivity))
  refine ⟨y,⟨hy,?_⟩,aligned_sign hN hf,fun C e g =>
    preserve_signed hj (commute_sign hN e) g⟩
  intro z
  rw [←u]
  exact ht.2 z

theorem joint_sector (hr : related P) (hs : symmetric A) (ht : AtTop A v)
    (hc : Together P S) (ha : ∀ i ∈ S, A * P i = P i * A) :
    ∃ y, AtTop A y ∧ ∀ i ∈ S, Aligned (P i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨v,ht,by simp⟩
  | @insert j S hj ih =>
    have H : Together P S := fun i hi k hk =>
      hc i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    obtain ⟨z,hz,hw⟩ := ih H (fun i hi => ha i (mem_insert_of_mem hi))
    obtain ⟨y,hy,hm,hf⟩ := impose_sign hs (hr.1 j) (ha j (mem_insert_self _ _)) hz
    refine ⟨y,hy,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact hm
    · exact hf (P i) (hc i hi j (mem_insert_self _ _)) (hw i h)

theorem omitted_zero {T : Finset ι} (hr : related P) (d : Covers P S T)
    (ht : ∀ j ∈ T, Aligned (P j) v) (i : ι) (hi : i∈S) (hn : i∉T) :
    ev (P i) v=0 := by
  obtain ⟨j,hj,h⟩ := d.2.2 i hi hn
  exact annihilated (hr.1 j) ((hr.2 i j).resolve_left h) (ht j hj)

#print axioms aligned_sign
#print axioms preserve_signed
#print axioms commute_weight
#print axioms impose_sign
#print axioms joint_sector
#print axioms omitted_zero
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

def Active (P : ι → Op E) (S : Finset ι) (i : ι) : Prop :=
  ∃ j ∈ S, P j * P i ≠ P i * P j

noncomputable def keep (P : ι → Op E) (S : Finset ι) (j : ι) : Finset ι := by
  classical
  exact S.filter (fun i => P i * P j = P j * P i)

theorem keep_def {i j : ι} : i∈keep P S j ↔ i∈S ∧ P i*P j=P j*P i := by
  classical
  simp [keep]

theorem keep_inside (P : ι → Op E) (S : Finset ι) (j : ι) :
    keep P S j ⊆ S := fun _ h => (keep_def.mp h).1

theorem smaller {j : ι} (ha : Active P S j) : keep P S j ⊂ S := by
  obtain ⟨i,hi,h⟩ := ha
  exact ⟨keep_inside _ _ _,fun hm => h (keep_def.mp (hm hi)).2⟩

theorem cover_lift {T : Finset ι} {j : ι} (hj : j∈S)
    (h : Covers P (keep P S j) T) : Covers P S T := by
  have c : j∈T := by
    by_contra hc
    obtain ⟨i,hi,he⟩ := h.2.2 j (keep_def.mpr ⟨hj,rfl⟩) hc
    exact he (keep_def.mp (h.1 hi)).2.symm
  refine ⟨fun _ hi => (keep_def.mp (h.1 hi)).1,h.2.1,?_⟩
  intro i hi hn
  by_cases q : P i * P j = P j * P i
  · exact h.2.2 i (keep_def.mpr ⟨hi,q⟩) hn
  · exact ⟨j,c,q⟩

theorem choose_active (h : ¬Together P S) (x : E) :
    ∃ j ∈ S, Active P S j ∧
      ∀ i ∈ S, P i*P j ≠ P j*P i → |ev (P i) x|≤|ev (P j) x| := by
  classical
  have hh : (S.filter (Active P S)).Nonempty := by
    unfold Together at h
    push Not at h
    obtain ⟨i,hi,j,hj,hne⟩ := h
    exact ⟨j,mem_filter.mpr ⟨hj,i,hi,hne⟩⟩
  obtain ⟨j,hj,hmax⟩ := exists_max_image (S.filter (Active P S)) (fun i => |ev (P i) x|) hh
  refine ⟨j,(mem_filter.mp hj).1,(mem_filter.mp hj).2,?_⟩
  intro i hi he
  exact hmax i (mem_filter.mpr ⟨hi,j,(mem_filter.mp hj).1,Ne.symm he⟩)

theorem pivot_score (hr : related P) (hv : ‖v‖=1) {i j : ι}
    (hn : N=P j ∨ N= -(P j)) (hf : Reflection N) (he : ev N v=|ev (P j) v|)
    (h : P i * P j ≠ P j * P i)
    (hm : |ev (P i) v| ≤ |ev (P j) v|) :
    ev (P i) v ≤ kappa*(1+ev N v) := by
  have d := anti_sign hn ((hr.2 i j).resolve_left h)
  apply pivot_bound _ (anti_bound (hr.1 i) hf d hv)
  rw [he]
  exact (le_abs_self _).trans hm

#print axioms keep_def
#print axioms keep_inside
#print axioms smaller
#print axioms cover_lift
#print axioms choose_active
#print axioms pivot_score
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

theorem restricted_sum {T : Finset ι} (w : ι → ℝ) (h : T ⊆ S)
    (hv : ∀ i ∈ S, i∉T → ev (P i) v = 0) :
    ev (weighted P w S) v = ev (weighted P w T) v := by
  rw [weight_ev,weight_ev]
  exact (sum_subset h (by intro i hi hn;rw [hv i hi hn,mul_zero])).symm

theorem keep_sum (w : ι → ℝ) {j : ι} (hr : related P)
    (hn : N=P j ∨ N= -(P j)) (hf : Reflection N) (hy : N v=v) :
    ev (weighted P w S) v=ev (weighted P w (keep P S j)) v := by
  apply restricted_sum w (keep_inside _ _ _)
  intro i hi hi'
  have d : P i * P j ≠ P j * P i := fun h => hi' (keep_def.mpr ⟨hi,h⟩)
  exact annihilated hf (anti_sign hn ((hr.2 i j).resolve_left d)) (Or.inl hy)

theorem reflected_cost (w : ι → ℝ) (hw : ∀ i, 0≤w i) {j : ι} (hr : related P)
    (hn : N=P j ∨ N= -(P j)) (hf : Reflection N)
    (hp : ∀ i ∈ S, P i*P j ≠ P j*P i → ev (P i) v≤kappa*(1+ev N v)) :
    ev (weighted P w S) v - ev (weighted P w S) (N v)
      ≤ 2*(1+ev N v)*(kappa*((∑ i ∈ S,w i)-(∑ i ∈ keep P S j,w i))) := by
  classical
  let D := S \ keep P S j
  let f (i : ι) := w i * ev (P i) v - w i * ev (P i) (N v)
  have sub := keep_inside P S j
  have e : ∑ i ∈ keep P S j,f i = 0 := by
    apply sum_eq_zero
    intro i hi
    unfold f
    rw [unchanged hf (commute_sign hn (keep_def.mp hi).2),sub_self]
  have a : (∑ i ∈ S,f i) = ∑ i ∈ D,f i := by
    have t := sum_sdiff (f:=f) sub
    rw [e,add_zero] at t
    exact t.symm
  have c : (∑ i ∈ S,w i)-(∑ i ∈ keep P S j,w i) = ∑ i ∈ D,w i :=
    (sum_sdiff_eq_sub sub).symm
  rw [weight_ev,weight_ev,←sum_sub_distrib]
  change (∑ i ∈ S,f i) ≤ _
  rw [a,c,mul_sum,mul_sum]
  apply sum_le_sum
  intro i hi
  obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
  have d : P i*P j ≠ P j*P i := fun h => h2 (keep_def.mpr ⟨h1,h⟩)
  unfold f
  rw [reversed hf (anti_sign hn ((hr.2 i j).resolve_left d))]
  linarith [mul_le_mul_of_nonneg_left (hp i h1 d) (hw i)]

theorem reduce_top (w : ι → ℝ) (hw : ∀ i, 0≤w i) (hr : related P)
    (h : AtTop (weighted P w S) v) (hc : ¬Together P S) :
    ∃ j ∈ S, Active P S j ∧ ∃ y, ‖y‖=1 ∧
      ev (weighted P w S) v ≤ ev (weighted P w (keep P S j)) y +
        kappa*((∑ i ∈ S,w i)-(∑ i ∈ keep P S j,w i)) := by
  obtain ⟨j,hj,ha,hm⟩ := choose_active hc v
  obtain ⟨N,hn,hf,he⟩ := pick_sign (hr.1 j) v
  have hp : 0 ≤ ev N v := he.symm ▸ abs_nonneg _
  obtain ⟨y,hy,hN,hd,_⟩ := projected_drop hf (weight_sym hr w S) h hp
  have d := reflected_cost w hw (j:=j) (S:=S) hr hn hf
    (fun i hi hi' => pivot_score hr h.1 hn hf he hi' (hm i hi hi'))
  rw [←hd,keep_sum w hr hn hf hN] at d
  refine ⟨j,hj,ha,y,hy,?_⟩
  linarith [le_of_mul_le_mul_left d (by positivity)]

#print axioms restricted_sum
#print axioms keep_sum
#print axioms reflected_cost
#print axioms reduce_top
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

theorem change_word {w z x : ℝ} (hu : |x|≤1) (h : |w-z|≤kappa*w) :
    w*x ≤ z*x + kappa*w := by
  have p := mul_le_mul_of_nonneg_left hu (abs_nonneg (w-z))
  rw [←abs_mul] at p
  linarith [le_abs_self ((w-z)*x)]

theorem change_price (hr : related P) (S : Finset ι) (w z : ι → ℝ)
    (he : ∀ i, |w i-z i| ≤ kappa*w i) (hv : ‖v‖=1) :
    ev (weighted P w S) v ≤ ev (weighted P z S) v + kappa*(∑ i ∈ S,w i) := by
  rw [weight_ev,weight_ev,mul_sum,←sum_add_distrib]
  exact sum_le_sum (fun i _ => change_word (ev_le_one (hr.1 i) v hv) (he i))

/-- A unit witness lying in a common eigenspace of a maximal commuting
sublist. Every omitted test has mean zero on this very witness. The two
price vectors can differ independently on each occurrence. -/
theorem exchange_bound [FiniteDimensional ℝ E] (hr : related P) (w z : ι → ℝ)
    (hw : ∀ i, 0≤w i) (he : ∀ i, |w i-z i|≤kappa*w i)
    (S : Finset ι) (v : E) (hv : ‖v‖=1) :
    ∃ T : Finset ι, ∃ y : E, Covers P S T ∧ ‖y‖=1 ∧ (∀ i ∈ T, Aligned (P i) y) ∧
      (∀ i ∈ S, i∉T → ev (P i) y=0) ∧
      ev (weighted P w S) v ≤ ev (weighted P z S) y + kappa*(∑ i ∈ S,w i) := by
  classical
  induction S using Finset.strongInductionOn generalizing v with
  | _ S ih =>
    by_cases ht : Together P S
    · obtain ⟨u,hu⟩ := exists_top (weighted P z S) v hv
      obtain ⟨y,hy,hs⟩ := joint_sector hr (weight_sym hr z S) hu ht
        (fun j hj => commute_weight z (fun i hi => ht i hi j hj))
      refine ⟨S,y,⟨Subset.rfl,ht,fun _ h e => (e h).elim⟩,hy.1,hs,
        fun _ h e => (e h).elim,?_⟩
      have h := hy.2 v
      rw [hv,one_pow,mul_one] at h
      exact (change_price hr S w z he hv).trans (add_le_add_left h _)
    obtain ⟨x,hx⟩ := exists_top (weighted P w S) v hv
    obtain ⟨j,hj,ha,u,hu,hd⟩ := reduce_top w hw hr hx ht
    obtain ⟨T,y,hc,hy,hT,_,hb⟩ := ih _ (smaller ha) u hu
    have lift := cover_lift hj hc
    have zero := omitted_zero hr lift hT
    refine ⟨T,y,lift,hy,hT,zero,?_⟩
    have same : ev (weighted P z S) y = ev (weighted P z (keep P S j)) y := by
      apply restricted_sum z (keep_inside P S j)
      intro i hi hn
      exact zero i hi (fun a => hn (hc.1 a))
    have h := hx.2 v
    rw [hv,one_pow,mul_one] at h
    rw [same]
    linarith

theorem aligned_unit {v : E} (hv : ‖v‖=1) (ha : Aligned A v) :
    ev A v = 1 ∨ ev A v= -1 := by
  rcases ha with h|h
  · left
    rw [ev,h,real_inner_self_eq_norm_sq,hv,one_pow]
  · right
    rw [ev,h,inner_neg_right,real_inner_self_eq_norm_sq,hv,one_pow]

theorem nonzero_commute {T : Finset ι} (hr : related P) (d : Covers P S T)
    (ht : ∀ j ∈ T, Aligned (P j) v)
    (i j : ι) (hi : i∈S) (hj : j∈S) (a : ev (P i) v ≠ 0) (b : ev (P j) v ≠ 0) :
    P i*P j=P j*P i := by
  classical
  exact d.2.1 i (Classical.byContradiction fun h => a (omitted_zero hr d ht i hi h))
    j (Classical.byContradiction fun h => b (omitted_zero hr d ht j hj h))

#print axioms change_word
#print axioms change_price
#print axioms exchange_bound
#print axioms aligned_unit
#print axioms nonzero_commute
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

noncomputable def energy (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (v : E) : ℝ :=
  ((∑ i ∈ S,w i)-ev (weighted P w S) v)/2

theorem scale_ev (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (v : E) (c : ℝ) :
    ev (weighted P (fun i => c*w i) S) v = c*ev (weighted P w S) v := by
  rw [weight_ev,weight_ev,mul_sum]
  exact sum_congr rfl (fun i _ => by ring)

theorem attenuate {c : ℝ} (hc : |1-c|≤kappa) {w : ℝ} (hw : 0≤w) :
    |w-c*w|≤kappa*w := by
  rw [show w-c*w=(1-c)*w by ring,abs_mul,abs_of_nonneg hw]
  exact mul_le_mul_of_nonneg_right hc hw

theorem sharp_multiplier : (1+kappa)/2=Real.sqrt 2/2 ∧
    (1-kappa)*(1+Real.sqrt 2/2)=1 := by
  unfold kappa
  exact ⟨by ring,by linarith [sqrt_two]⟩

theorem rejection_estimate {x y m : ℝ} (h : x≤(1-kappa)*y+kappa*m) :
    (m-y)/2 ≤ (1+Real.sqrt 2/2)*((m-x)/2) := by
  apply le_of_mul_le_mul_left _ (show 0<1-kappa by linarith [kappa_small])
  rw [←mul_assoc,sharp_multiplier.2]
  linarith

theorem energy_bound [FiniteDimensional ℝ E] (hr : related P) (w : ι → ℝ)
    (hw : ∀ i, 0≤w i) (S : Finset ι) (v : E) (hv : ‖v‖=1) :
    ∃ T : Finset ι, ∃ y : E, Covers P S T ∧ ‖y‖=1 ∧ (∀ i ∈ T, Aligned (P i) y) ∧
      energy P w S y ≤ (1+Real.sqrt 2/2)*energy P w S v := by
  have h : |1-(1-kappa)|≤kappa := by
    rw [sub_sub_cancel,abs_of_pos kappa_pos]
  obtain ⟨T,y,hc,hy,ht,_,hd⟩ := exchange_bound hr w _ hw
    (fun i => attenuate h (hw i)) S v hv
  rw [scale_ev] at hd
  exact ⟨T,y,hc,hy,ht,rejection_estimate hd⟩

theorem kappa_third : 1/3 ≤ kappa := by
  nlinarith [kappa_eq,kappa_pos]

theorem outside_radius {p a : ℝ} (hp : 0≤p) (ha : p≤a) (hb : a≤1) :
    |1-a/((1+p)/2)| ≤ (1-p)/(1+p) := by
  rw [abs_le]
  constructor <;> field_simp <;> linarith

theorem partial_projection {p a r s : ℝ} (hp : 0≤p) (hu : p≤1/3) (ha : p≤a) (hb : a≤1)
    (hc : |r-s| + kappa*|s| ≤ kappa) :
    ((1+p)/2)*((1+r)/2) ≤ (1+a*s)/2 := by
  have hs : 0≤1-|s| := by
    apply nonneg_of_mul_nonneg_left _ kappa_pos
    linarith [abs_nonneg (r-s)]
  have hk : (1+p)*kappa ≤ 1-p := by nlinarith [kappa_small,kappa_pos]
  have t := mul_le_mul_of_nonneg_right hk hs
  have h := mul_le_mul_of_nonneg_left
    (show r-s≤kappa*(1-|s|) by linarith [le_abs_self (r-s)]) (show 0≤1+p by linarith)
  have x : |1+p-2*a|≤1-p := abs_le.mpr ⟨by linarith,by linarith⟩
  have g := mul_le_mul_of_nonneg_right x (abs_nonneg s)
  rw [←abs_mul] at g
  linarith [le_abs_self ((1+p-2*a)*s)]

#print axioms scale_ev
#print axioms attenuate
#print axioms sharp_multiplier
#print axioms rejection_estimate
#print axioms energy_bound
#print axioms kappa_third
#print axioms outside_radius
#print axioms partial_projection
end PauliPrices

namespace PauliPrices
open Finset

noncomputable def rate : ℝ := 127/327
noncomputable def cut : ℝ := 123/200
noncomputable def radius : ℝ := 247/500
noncomputable def start : ℝ := 41021/65400
noncomputable def magic : ℝ := Real.sqrt 2/2
noncomputable def hull (x y : ℝ) : ℝ :=
  2*(1-cut)*(y+(1-cut)/2-rate*(2-cut-x+2*(7071/10000)*(cut+x-1)))
noncomputable def lineBound (x : ℝ) : ℝ :=
  (1-cut^2+(17/25)^2+(2/5)^2-2*(17/25)*x)/(2*(2/5))

theorem rate_pos : 0<rate := by norm_num [rate]
theorem cut_pos : 0<cut := by norm_num [cut]
theorem cut_half : 1/2<cut := by norm_num [cut]
theorem cut_lt : cut<1 := by norm_num [cut]
theorem radius_pos : 0<radius := by norm_num [radius]
theorem start_rate : start=rate*(1+cut) := by norm_num [start,rate,cut]
theorem cut_start : cut<start := by norm_num [cut,start]
theorem radius_budget : 1-2*cut^2≤radius^2 := by norm_num [cut,radius]
theorem radius_small : 0 < cut^2-radius^2 := by norm_num [cut,radius]

theorem magic_sq : magic^2=1/2 := by
  unfold magic
  linarith [sqrt_two]

theorem magic_lo : 7071/10000 ≤ magic := by
  have p : 0≤magic := by unfold magic;positivity
  nlinarith [magic_sq]

theorem magic_hi : magic<1 := by nlinarith [magic_sq]
theorem magic_pos : 0<magic := by linarith [magic_lo]

theorem magic_identity (s : ℝ) :
    2*(1-magic)*(1+magic*s) = 2-s+2*magic*(s-1) := by
  linear_combination -2*s*magic_sq

theorem min_effect {x z : ℝ} (hx : cut ≤ x) (hz : cut ≤ z) :
    rate*(2-cut-x+2*(7071/10000)*(cut+x-1)) ≤
      2*rate*(1-magic)*(1+magic*(z+x)) := by
  rw [show 2*rate*(1-magic)*(1+magic*(z+x)) =
    rate*(2*(1-magic)*(1+magic*(z+x))) by ring]
  apply mul_le_mul_of_nonneg_left _ rate_pos.le
  rw [magic_identity]
  have hp := mul_nonneg (sub_nonneg.mpr magic_lo)
    (show 0≤cut+x-1 by linarith [cut_half])
  have hq := mul_nonneg (show 0≤2*magic-1 by linarith [magic_lo])
    (sub_nonneg.mpr hz)
  linarith

theorem hull_larger {x y z a : ℝ} (hx : cut≤x) (hz : cut≤z) (hz1 : z≤1)
    (ha : 0≤a) (hh : hull x y ≤ a) :
    2*(1-z)*(y+(1-z)/2-2*rate*(1-magic)*(1+magic*(z+x))) ≤ a := by
  have h := min_effect hx hz
  unfold hull at hh
  by_cases ht : 0 ≤ y+(1-z)/2-2*rate*(1-magic)*(1+magic*(z+x))
  · apply le_trans _ hh
    exact mul_le_mul (by linarith) (by linarith) ht (by linarith [cut_lt])
  · exact le_trans (mul_nonpos_of_nonneg_of_nonpos (by linarith) (le_of_not_ge ht)) ha

#print axioms rate_pos
#print axioms cut_pos
#print axioms cut_half
#print axioms cut_lt
#print axioms radius_pos
#print axioms start_rate
#print axioms cut_start
#print axioms radius_budget
#print axioms radius_small
#print axioms magic_sq
#print axioms magic_lo
#print axioms magic_hi
#print axioms magic_pos
#print axioms magic_identity
#print axioms min_effect
#print axioms hull_larger
end PauliPrices

namespace PauliPrices
open Finset

theorem quadratic_positive {A B C : ℝ} (hA : 0<A) (hD : B^2<4*A*C) (x : ℝ) :
    0<A*x^2+B*x+C := by
  apply pos_of_mul_pos_right _ (show 0≤4*A by positivity)
  linarith [sq_nonneg (2*A*x+B)]

theorem hull_high {x : ℝ} (hx : start≤x) : hull x x ≤ x^2 := by
  unfold hull rate cut
  unfold start at hx
  linarith [sq_nonneg (x-41021/65400)]

theorem hull_second {x : ℝ} (hx : start≤x) :
    hull x start ≤ x*start-(247/647)*(2/5)^2 := by
  unfold hull start rate cut
  unfold start at hx
  linarith

theorem hull_formula (x : ℝ) :
    (x-cut)*(x*start-hull x start)-(start-cut)*(2/5)^2+
      ((2*(2/5)+radius)*(start-cut)-radius*(x-cut))*lineBound x =
    (260112109/163500000)*x^2-(150222661/69760000)*x+
       19064021144881/26160000000000 := by
  unfold hull lineBound start rate cut radius
  ring

theorem hull_quad (x : ℝ) :
    0 < (x-cut)*(x*start-hull x start)-(start-cut)*(2/5)^2+
      ((2*(2/5)+radius)*(start-cut)-radius*(x-cut))*lineBound x := by
  rw [hull_formula,sub_eq_add_neg,←neg_mul]
  apply quadratic_positive <;> norm_num

theorem tangent_disk {d x : ℝ} (h : d^2+x^2≤1-cut^2) : d≤lineBound x := by
  unfold lineBound
  apply (le_div_iff₀ (by norm_num : (0:ℝ)<2*(2/5))).mpr
  linarith [sq_nonneg (x-17/25),sq_nonneg (d-2/5)]

theorem high_mixture {g d : ℝ} (hd : 0≤d) (hg : 247/647≤g) :
    -(247/647)*(2/5)^2 ≤ g*d^2 - (1-g)*radius*d := by
  unfold radius
  linarith [sq_nonneg (d-2/5),mul_nonneg (sub_nonneg.mpr hg) (sq_nonneg d),
    mul_nonneg (sub_nonneg.mpr hg) hd]

theorem low_mixture {x d g : ℝ} (hx : start≤x) (hd : d^2+x^2≤1-cut^2)
    (e : g*(x-cut)=start-cut) (hg : g≤247/647) :
    hull x start ≤ x*start + g*d^2 - (1-g)*radius*d := by
  have h : 0<x-cut := sub_pos.mpr (cut_start.trans_le hx)
  have f : 0≤g := nonneg_of_mul_nonneg_left (e.symm ▸ sub_nonneg.mpr cut_start.le) h
  have v : (2*(2/5)+radius)*g-radius≤0 := by unfold radius;linarith
  have t := mul_le_mul_of_nonpos_left (tangent_disk hd) v
  have s := mul_nonneg f (sq_nonneg (d-2/5))
  have q := hull_quad x
  rw [←e] at q
  have p : 0≤x*start-hull x start-g*(2/5)^2+
      ((2*(2/5)+radius)*g-radius)*lineBound x := by
    apply nonneg_of_mul_nonneg_right _ h
    linarith
  linarith

#print axioms quadratic_positive
#print axioms hull_high
#print axioms hull_second
#print axioms hull_formula
#print axioms hull_quad
#print axioms tangent_disk
#print axioms high_mixture
#print axioms low_mixture
end PauliPrices

namespace PauliPrices
open Finset

noncomputable def residual (x d g : ℝ) :=
    x*(cut+g*(x-cut)) + g*d^2 - (1-g)*radius*d -
      hull x (cut+g*(x-cut))

theorem residual_ge {x d g : ℝ} (hx : start≤x) (hd : d^2+x^2≤1-cut^2)
    (hd0 : 0≤d) (e : g*(x-cut)=start-cut) : 0≤residual x d g := by
  unfold residual
  rw [e,show ∀ a b : ℝ, a+(b-a)=b from by intros;ring]
  rcases le_total g (247/647) with h|h
  · linarith [low_mixture hx hd e h]
  · linarith [high_mixture hd0 h,hull_second hx]

theorem residual_one {x : ℝ} (hx : start≤x) (d : ℝ) : 0≤residual x d 1 := by
  unfold residual
  rw [one_mul,show ∀ a b : ℝ, a+(b-a)=b from by intros;ring]
  linarith [hull_high hx,sq_nonneg d]

theorem residual_segment (x d a b : ℝ) :
    (1-a)*residual x d b =
      (1-b)*residual x d a+(b-a)*residual x d 1 := by
  unfold residual hull
  ring

theorem interpolation {x y d g : ℝ} (hy : start<y) (hx : y≤x)
    (hd : d^2+x^2≤1-cut^2) (hd0 : 0≤d) (eg : g*(x-cut)=y-cut) :
    hull x y ≤ x*y + g*d^2 - (1-g)*radius*d := by
  let a := (start-cut)/(x-cut)
  have h : 0<x-cut := sub_pos.mpr ((cut_start.trans hy).trans_le hx)
  have ea : a*(x-cut)=start-cut := div_mul_cancel₀ _ (ne_of_gt h)
  have ha : a<1 := by apply lt_of_mul_lt_mul_right _ h.le;linarith
  have hag : a≤g := by apply le_of_mul_le_mul_right _ h;linarith
  have hg : g≤1 := by apply le_of_mul_le_mul_right _ h;linarith
  have l := mul_nonneg (sub_nonneg.mpr hg)
    (residual_ge (hy.le.trans hx) hd hd0 ea)
  have t := mul_nonneg (sub_nonneg.mpr hag) (residual_one (hy.le.trans hx) d)
  have j : 0 ≤ residual x d g := by
    apply nonneg_of_mul_nonneg_right _ (sub_pos.mpr ha)
    rw [residual_segment]
    exact add_nonneg l t
  unfold residual at j
  rw [eg,show ∀ a b : ℝ, a+(b-a)=b from by intros;ring] at j
  exact sub_nonneg.mp j

theorem residual_positive {x y d g : ℝ} (hy : start<y) (hx : y≤x)
    (hd : d^2+x^2≤1-cut^2) (hd0 : 0≤d) (hg : 0≤g) :
    0<x*y + g*d^2 - (1-g)*radius*d := by
  have a := cut_start.trans hy
  have b := a.le.trans hx
  have h : d≤radius := by
    have c := (sq_le_sq₀ cut_pos.le (cut_pos.le.trans b)).mpr b
    apply (sq_le_sq₀ hd0 radius_pos.le).mp
    linarith [radius_budget]
  have s := mul_le_mul b a.le cut_pos.le (cut_pos.le.trans b)
  have t : (1-g)*radius*d ≤ radius*radius :=
    mul_le_mul (mul_le_of_le_one_left radius_pos.le (by linarith)) h hd0 radius_pos.le
  linarith [radius_small,mul_nonneg hg (sq_nonneg d)]

#print axioms residual_ge
#print axioms residual_one
#print axioms residual_segment
#print axioms interpolation
#print axioms residual_positive
end PauliPrices

namespace PauliPrices
open Finset

theorem actual_fraction {x y f : ℝ} (hy : start<y) (hf : f≤1)
    (hold : y-f*x≤(1-f)*cut) (hf0 : 0≤f) :
    y≤x ∧ ∃ g, 0≤g ∧ g≤f ∧ g*(x-cut)=y-cut := by
  have h : cut<y := cut_start.trans hy
  have hp : cut<x := by
    by_contra! hq
    linarith [mul_le_mul_of_nonneg_left hq hf0]
  have sp := sub_pos.mpr hp
  have hx : y≤x := by
    linarith [mul_le_mul_of_nonneg_right hf sp.le]
  refine ⟨hx,(y-cut)/(x-cut),div_nonneg (sub_nonneg.mpr h.le) sp.le,?_,
    div_mul_cancel₀ _ (ne_of_gt sp)⟩
  rw [div_le_iff₀ sp]
  linarith

theorem radius_order {x y f g c : ℝ} (h : y≤x) (hx : 0≤x) (hxc : x^2≤c)
    (hf : f≤1) (hg : g≤f) :
    (1-f)^2*c-(y-f*x)^2 ≤ (1-g)^2*c-(y-g*x)^2 := by
  have m : 0 ≤ (2-f-g)*(c-x^2)+2*x*(x-y) :=
    add_nonneg (mul_nonneg (by linarith) (by linarith))
      (mul_nonneg (by positivity) (by linarith))
  linarith [mul_nonneg (sub_nonneg.mpr hg) m]

theorem radius_cap {x y f g c t : ℝ} (h : start<y) (hx : y≤x) (hxc : x^2≤c)
    (hc : c≤1-cut^2) (hf : f≤1) (hg : g≤f) (e : g*(x-cut)=y-cut)
    (ht : 0≤t) (hs : t^2+(y-f*x)^2 ≤ (1-f)^2*c) :
    t ≤ (1-g)*radius := by
  have hp : 0≤x := (cut_pos.trans (cut_start.trans h)).le.trans hx
  have z := radius_order hx hp hxc hf hg
  have y1 : y-g*x=(1-g)*cut := by linarith
  rw [y1,mul_pow] at z
  have v : c-cut^2≤radius^2 := by linarith [radius_budget]
  apply (sq_le_sq₀ ht (mul_nonneg (by linarith) radius_pos.le)).mp
  rw [mul_pow]
  linarith [mul_le_mul_of_nonneg_left v (sq_nonneg (1-g))]

theorem cone_bound {x y f z c t d b : ℝ}
    (hy : start<y) (hf : f≤1) (hf0 : 0≤f)
    (hold : y-f*x≤(1-f)*cut) (hd : d^2+x^2≤c)
    (hc : c≤1-cut^2) (hd0 : 0≤d)
    (ht : 0≤t) (hs : t^2+(y-f*x)^2 ≤ (1-f)^2*c)
    (hz : cut≤z) (hu : z≤1)
    (hb : x*y+f*d^2-d*t ≤ b) :
    2*(1-z)*(y+(1-z)/2-2*rate*(1-magic)*(1+magic*(z+x))) ≤ b := by
  obtain ⟨hx,g,hg,hgf,e⟩ := actual_fraction hy hf hold hf0
  have cap := radius_cap hy hx (by linarith [sq_nonneg d] : x^2≤c) hc hf hgf e ht hs
  have disk := hd.trans hc
  have a := residual_positive hy hx disk hd0 hg
  have a1 := hull_larger ((cut_start.trans hy).le.trans hx) hz hu a.le
    (interpolation hy hx disk hd0 e)
  linarith [mul_le_mul_of_nonneg_left cap hd0,mul_le_mul_of_nonneg_right hgf (sq_nonneg d)]

#print axioms actual_fraction
#print axioms radius_order
#print axioms radius_cap
#print axioms cone_bound
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}

theorem centered {q e : E} (he : ‖e‖=1) {x : ℝ} (hx : ⟪e,q⟫_ℝ=x) :
    ‖q-x • e‖^2+x^2=‖q‖^2 := by
  rw [norm_sub_sq_real,real_inner_smul_right,real_inner_comm e q,hx,
      norm_smul,Real.norm_eq_abs,he,mul_one,sq_abs]
  ring

theorem centered_inner {q m e : E} (he : ‖e‖=1) {x y : ℝ}
    (hx : ⟪e,q⟫_ℝ=x) (hy : ⟪e,m⟫_ℝ=y) (f : ℝ) :
    x*y+f*‖q-x • e‖^2 -
      ‖q-x • e‖*‖(m-f • q)-(y-f*x) • e‖ ≤ ⟪q,m⟫_ℝ := by
  have c := neg_le_abs ⟪q-x • e,(m-f • q)-(y-f*x) • e⟫_ℝ
  have k := c.trans (abs_real_inner_le_norm _ _)
  simp only [inner_sub_left,inner_sub_right,real_inner_smul_left,real_inner_smul_right,
    real_inner_self_eq_norm_sq,he,one_pow,real_inner_comm e q,hx,hy] at k
  have z := centered he hx
  linear_combination k + f*z

theorem geometric_bound {q m e : E} {x y f z : ℝ} (he : ‖e‖=1)
    (heq : ⟪e,q⟫_ℝ=x) (hem : ⟪e,m⟫_ℝ=y)
    (hq : ‖q‖^2≤1-z^2) (hr : ‖m-f • q‖^2≤(1-f)^2*(1-z^2))
    (hy : start<y) (hf : f≤1) (hf0 : 0≤f)
    (hold : y-f*x≤(1-f)*cut) (hz : cut≤z) (h1 : z≤1) :
    2*(1-z)*(y+(1-z)/2-2*rate*(1-magic)*(1+magic*(z+x))) ≤ ⟪q,m⟫_ℝ := by
  have hco : ⟪e,m-f • q⟫_ℝ = y-f*x := by
    rw [inner_sub_right,real_inner_smul_right,hem,heq]
  have h : 1-z^2≤1-cut^2 := by
    linarith [(sq_le_sq₀ cut_pos.le (cut_pos.le.trans hz)).mpr hz]
  exact cone_bound hy hf hf0 hold ((centered he heq).le.trans hq) h (norm_nonneg _)
    (norm_nonneg _) ((centered he hco).le.trans hr) hz h1
    (centered_inner he heq hem f)

#print axioms centered
#print axioms centered_inner
#print axioms geometric_bound
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

noncomputable def part (N A : Op E) (v : E) := (‖v-N v‖/2 : ℝ) • A (v+N v)

noncomputable def axisMinus (N : Op E) (v : E) := ‖v-N v‖⁻¹ • (v-N v)

theorem minus_square (hn : Reflection N) (hv : ‖v‖=1) :
    ‖v-N v‖^2=2*(1-ev N v) := by
  rw [norm_sub_sq_real,reflection_unit hn,hv]
  unfold ev
  ring

theorem plus_square (hn : Reflection N) (hv : ‖v‖=1) :
    ‖v+N v‖^2=2*(1+ev N v) := by
  rw [norm_add_sq_real,reflection_unit hn,hv]
  unfold ev
  ring

theorem minus_positive (hn : Reflection N) (hv : ‖v‖=1) (h : ev N v<1) :
    v-N v≠0 := by
  intro e
  have t := minus_square hn hv
  rw [e,norm_zero] at t
  linarith

theorem part_norm (hn : Reflection N) (hv : ‖v‖=1) (A : Op E) {c : ℝ} (h0 : 0≤c)
    (h : ∀ u, ‖A u‖≤c*‖u‖) :
    ‖part N A v‖^2≤c^2*(1-(ev N v)^2) := by
  have t := (sq_le_sq₀ (norm_nonneg _) (show 0≤c*‖v+N v‖ by positivity)).mpr (h (v+N v))
  rw [mul_pow,plus_square hn hv] at t
  rw [part,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs,div_pow,minus_square hn hv]
  have k := (ev_le_one hn v hv)
  have d : 0≤1-ev N v := sub_nonneg.mpr ((le_abs_self _).trans k)
  linarith [mul_le_mul_of_nonneg_left t d]

theorem part_smul (N A B : Op E) (v : E) (f : ℝ) :
    part N (A-f • B) v=part N A v - f • part N B v := by
  simp only [part,sub_apply,smul_apply,smul_sub]
  rw [smul_comm f]

theorem part_mean (hn : Reflection N) (ha : symmetric A) (hv : ‖v‖=1)
    (h : ev N v<1) (he : A*N= -(N*A)) :
    ⟪axisMinus N v,part N A v⟫_ℝ=ev A v := by
  have hnz := norm_pos_iff.mpr (minus_positive hn hv h)
  have m := reversed hn he v
  unfold ev at m
  rw [axisMinus,part,real_inner_smul_left,real_inner_smul_right,
    map_add,inner_sub_left,inner_add_right,inner_add_right,ha v (N v),
    real_inner_comm (N v) (A v),m]
  unfold ev
  field_simp
  ring

theorem part_product (hn : Reflection N) (hv : ‖v‖=1)
    (ha : A*N= -(N*A)) (hb : B*N= -(N*B)) :
    ⟪part N A v,part N B v⟫_ℝ = 2*(1-ev N v) *
    (⟪A (N v),B v⟫_ℝ + ⟪A (v-N v),B (v-N v)⟫_ℝ/4) := by
  have c : ⟪A v,B (N v)⟫_ℝ=⟪A (N v),B v⟫_ℝ := by
    rw [anti_action ha,anti_action hb,inner_neg_left,inner_neg_right,hn.sym]
  rw [part,part,real_inner_smul_left,real_inner_smul_right,←mul_assoc,
    ←sq,div_pow,minus_square hn hv]
  simp only [map_add,map_sub,inner_add_left,inner_add_right,inner_sub_left,inner_sub_right,c]
  ring

#print axioms minus_square
#print axioms plus_square
#print axioms minus_positive
#print axioms part_norm
#print axioms part_smul
#print axioms part_mean
#print axioms part_product
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

theorem unit_on_axis (hn : Reflection N) (hv : ‖v‖=1) (h : ev N v=1) :
    N v=v := by
  have u := minus_square hn hv
  rw [h,sub_self,mul_zero] at u
  exact (sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp u))).symm

theorem anti_nonzero_bound (hn : Reflection N) (hv : ‖v‖=1)
    (h : 0<ev A v) (ha : A*N= -(N*A)) : ev N v<1 := by
  have a := (le_abs_self _).trans (ev_le_one hn v hv)
  refine lt_of_le_of_ne a ?_
  intro he
  exact h.ne' (annihilated hn ha (Or.inl (unit_on_axis hn hv he)))

theorem part_upper (hn : Reflection N) (hv : ‖v‖=1)
    (ha : A*N= -(N*A)) (hb : B*N= -(N*B))
    (ca : ∀ u, ‖A u‖≤‖u‖) (cb : ∀ u, ‖B u‖≤‖u‖) :
    ⟪part N A v,part N B v⟫_ℝ ≤
      2*(1-ev N v)*(⟪A (N v),B v⟫_ℝ + (1-ev N v)/2) := by
  have hp := (le_abs_self _).trans (ev_le_one hn v hv)
  have c := abs_real_inner_le_norm (A (v-N v)) (B (v-N v))
  have z := ((le_abs_self _).trans c).trans
    (mul_le_mul (ca _) (cb _) (norm_nonneg _) (norm_nonneg _))
  rw [←sq,minus_square hn hv] at z
  rw [part_product hn hv ha hb]
  exact mul_le_mul_of_nonneg_left (by linarith) (by linarith)

/-- Here A is the normalized average of selected neighbors, and B the
average of the whole neighborhood. Both anticommute with N. -/
theorem neighborhood_inequality (hn : Reflection N) (hv : ‖v‖=1)
    (ha : A*N= -(N*A)) (hb : B*N= -(N*B))
    (sa : symmetric A) (sb : symmetric B)
    (ca : ∀ u, ‖A u‖≤‖u‖) (cb : ∀ u, ‖B u‖≤‖u‖)
    {f : ℝ} (hf0 : 0≤f) (hf1 : f≤1)
    (cr : ∀ u, ‖(B-f • A) u‖≤(1-f)*‖u‖)
    (hc : ev B v-f*ev A v≤(1-f)*cut)
    (hz : cut≤ev N v) (hy : start<ev B v) :
    ev B v - ⟪A (N v),B v⟫_ℝ ≤ 2*rate*(1-magic)*(1+magic*(ev N v+ev A v)) := by
  have vz := anti_nonzero_bound hn hv (cut_pos.trans (cut_start.trans hy)) hb
  have h := normalize_any _ (minus_positive hn hv vz)
  have a := part_norm hn hv A (by norm_num : (0:ℝ)≤1)
    (fun u => by rw [one_mul];exact ca u)
  rw [one_pow,one_mul] at a
  have b := part_norm hn hv (B-f • A) (sub_nonneg.mpr hf1) cr
  rw [part_smul] at b
  have p := geometric_bound h (part_mean hn sa hv vz ha) (part_mean hn sb hv vz hb)
    a b hy hf1 hf0 hc hz vz.le
  have r := le_of_mul_le_mul_left (p.trans (part_upper hn hv ha hb ca cb))
    (by linarith)
  linarith

#print axioms unit_on_axis
#print axioms anti_nonzero_bound
#print axioms part_upper
#print axioms neighborhood_inequality
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

noncomputable def mass (w : ι → ℝ) (S : Finset ι) := ∑ i ∈ S, w i

noncomputable def average (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) : Op E :=
  (mass w S)⁻¹ • weighted P w S

theorem mass_pos {w : ι → ℝ} (hw : ∀ i, 0<w i) (h : S.Nonempty) :
    0 < mass w S := sum_pos (fun i _ => hw i) h

theorem mass_inc {T : Finset ι} {w : ι → ℝ} (hw : ∀ i, 0<w i)
    (h : T⊆S) : mass w T ≤ mass w S :=
  sum_le_sum_of_subset_of_nonneg h (fun i _ _ => (hw i).le)

theorem weighted_limit {w : ι → ℝ} (hw : ∀ i, 0<w i) (S : Finset ι)
    (hr : related P) (v : E) : ‖weighted P w S v‖≤mass w S*‖v‖ := by
  rw [mass,sum_mul,weighted,sum_apply]
  apply (norm_sum_le _ _).trans
  apply sum_le_sum
  intro i _
  rw [smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (hw i),reflection_unit (hr.1 i)]

theorem scaled_average {w : ι → ℝ} (h : 0<mass w S) (P : ι → Op E) :
    mass w S • average P w S=weighted P w S := by
  rw [average,smul_smul,mul_inv_cancel₀ h.ne',one_smul]

theorem mean_ev {w : ι → ℝ} (h : 0<mass w S) (P : ι → Op E) (v : E) :
    mass w S * ev (average P w S) v = ev (weighted P w S) v := by
  rw [←scaled_average h P,ev,ev,smul_apply,real_inner_smul_right]

theorem average_limit {w : ι → ℝ} (hw : ∀ i, 0<w i) (h : 0<mass w S)
    (hr : related P) (v : E) : ‖average P w S v‖≤‖v‖ := by
  rw [average,smul_apply,norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr h)]
  exact (inv_mul_le_iff₀ h).mpr (weighted_limit hw S hr v)

theorem average_sym (w : ι → ℝ) (S : Finset ι) (hr : related P) :
    symmetric (average P w S) := by
  intro x y
  rw [average,smul_apply,smul_apply,real_inner_smul_left,real_inner_smul_right,weight_sym hr]

theorem average_anti (w : ι → ℝ) (h : ∀ i∈ S, P i*N= -(N*P i)) :
    average P w S*N= -(N*average P w S) := by
  rw [average,smul_mul_assoc,mul_smul_comm,←smul_neg]
  congr 1
  unfold weighted
  rw [sum_mul,mul_sum,←sum_neg_distrib]
  apply sum_congr rfl
  intro i hi
  rw [smul_mul_assoc,mul_smul_comm,h i hi,smul_neg]

theorem weighted_below (P : ι → Op E) {w : ι → ℝ} (hw : ∀ i, 0<w i)
    {c : ℝ} (h : ∀ i ∈ S, ev (P i) v ≤ c) :
    ev (weighted P w S) v ≤ mass w S*c := by
  rw [weight_ev,mass,sum_mul]
  exact sum_le_sum (fun i hi => mul_le_mul_of_nonneg_left (h i hi) (hw i).le)

#print axioms mass_pos
#print axioms mass_inc
#print axioms weighted_limit
#print axioms scaled_average
#print axioms mean_ev
#print axioms average_limit
#print axioms average_sym
#print axioms average_anti
#print axioms weighted_below
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

variable {T : Finset ι} {w : ι → ℝ}

theorem difference_mean [DecidableEq ι] (P : ι → Op E) (h : T⊆S)
    (hs : 0<mass w S) (ht : 0<mass w T) :
    mass w S • (average P w S-(mass w T/mass w S) • average P w T) =
       weighted P w (S \ T) := by
  rw [smul_sub,smul_smul,mul_div_cancel₀ _ hs.ne',scaled_average hs,scaled_average ht]
  exact (sum_sdiff_eq_sub h).symm

theorem residual_norm (hr : related P) (hw : ∀ i, 0<w i) (h : T⊆S)
    (hs : 0<mass w S) (ht : 0<mass w T) (v : E) :
    ‖(average P w S-(mass w T/mass w S) • average P w T) v‖≤
      (1-mass w T/mass w S)*‖v‖ := by
  classical
  have t := weighted_limit hw (S \ T) hr v
  have e : mass w (S \ T)=mass w S-mass w T := sum_sdiff_eq_sub h
  rw [←difference_mean P h hs ht,smul_apply,norm_smul,Real.norm_eq_abs,
    abs_of_pos hs,e] at t
  apply le_of_mul_le_mul_left _ hs
  rw [←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hs.ne']
  exact t

theorem residual_mean (P : ι → Op E) (hw : ∀ i, 0<w i) (h : T⊆S)
    (hs : 0<mass w S) (ht : 0<mass w T)
    (low : ∀ i∈S,i∉T → ev (P i) v≤cut) :
    ev (average P w S) v - (mass w T/mass w S)*ev (average P w T) v ≤
      (1-mass w T/mass w S)*cut := by
  classical
  have t := weighted_below P hw (S:=S \ T) (fun i hi =>
    low i (mem_sdiff.mp hi).1 (mem_sdiff.mp hi).2)
  have e : mass w (S \ T)=mass w S-mass w T := sum_sdiff_eq_sub h
  rw [e,weight_ev,sum_sdiff_eq_sub h,←weight_ev,←weight_ev] at t
  apply le_of_mul_le_mul_left _ hs
  rw [mul_sub,←mul_assoc,mul_div_cancel₀ _ hs.ne',mean_ev ht,mean_ev hs,
    ←mul_assoc,mul_sub,mul_one,mul_div_cancel₀ _ hs.ne']
  exact t

theorem neighbor_comparison (hn : Reflection N) (hr : related P)
    (hw : ∀ i, 0<w i) (hv : ‖v‖=1) (h : T⊆S)
    (hs : 0<mass w S) (ht : 0<mass w T)
    (anti : ∀ i ∈ S, P i*N= -(N*P i))
    (low : ∀ i∈S,i∉T → ev (P i) v≤cut)
    (hz : cut≤ev N v) (hy : start<ev (average P w S) v) :
    ev (average P w S) v - ⟪average P w T (N v),average P w S v⟫_ℝ ≤
      2*rate*(1-magic)*(1+magic*(ev N v+ev (average P w T) v)) := by
  exact neighborhood_inequality hn hv (average_anti w fun i hi => anti i (h hi))
    (average_anti w anti) (average_sym _ _ hr) (average_sym _ _ hr)
    (average_limit hw ht hr) (average_limit hw hs hr)
    (div_nonneg ht.le hs.le) ((div_le_one hs).mpr (mass_inc hw h))
    (residual_norm hr hw h hs ht) (residual_mean P hw h hs ht low) hz hy

#print axioms difference_mean
#print axioms residual_norm
#print axioms residual_mean
#print axioms neighbor_comparison
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

noncomputable def portion (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (v : E) (Z X : Op E) : ℝ :=
  ev (weighted P w S) v - ⟪X (Z v),weighted P w S v⟫_ℝ -
   mass w S * (2*rate*(1-magic)*(1+magic*(ev Z v+ev X v)))

theorem averaged_inner {T : Finset ι} {w : ι → ℝ} (ht : 0<mass w T)
    (P : ι → Op E) (x y : E) :
    (∑ j ∈ T,w j * ⟪P j x,y⟫_ℝ) = mass w T * ⟪average P w T x,y⟫_ℝ := by
  rw [←real_inner_smul_left,←smul_apply,scaled_average ht]
  simp only [weighted,sum_apply,sum_inner,smul_apply,real_inner_smul_left]

theorem average_portion {T : Finset ι} {w : ι → ℝ} (ht : 0<mass w T)
    (P : ι → Op E) (v : E) (S : Finset ι) (N : Op E) :
    (∑ j ∈ T,w j*portion P w S v N (P j)) =
      mass w T * portion P w S v N (average P w T) := by
  have hh : ∀ X : Op E, portion P w S v N X =
      (ev (weighted P w S) v - mass w S*(2*rate*(1-magic)*(1+magic*ev N v))) -
      ⟪X (N v),weighted P w S v⟫_ℝ - ev X v * (mass w S*(2*rate*(1-magic)*magic)) := by
    intro X;unfold portion;ring
  have split : ∀ u a b c d : ℝ, u*(a-b-c*d)=u*a-u*b-u*c*d := by intros;ring
  simp_rw [hh,split]
  rw [sum_sub_distrib,sum_sub_distrib,averaged_inner ht P,←sum_mul,
    ←sum_mul,←weight_ev,←mean_ev ht]
  rfl

theorem centers_nonpositive {T : Finset ι} {w : ι → ℝ} (hn : Reflection N) (hr : related P)
    (hw : ∀ i, 0<w i) (hv : ‖v‖=1) (h : T⊆S) (hs : 0<mass w S)
    (anti : ∀ i ∈ S, P i*N= -(N*P i))
    (low : ∀ i∈S,i∉T → ev (P i) v≤cut)
    (hz : cut≤ev N v) (hy : start<ev (average P w S) v) :
    (∑ j ∈ T,w j*portion P w S v N (P j)) ≤ 0 := by
  rcases T.eq_empty_or_nonempty with hT|hT
  · simp [hT]
  have ht := mass_pos hw hT
  rw [average_portion ht]
  apply mul_nonpos_of_nonneg_of_nonpos ht.le
  have r := mul_le_mul_of_nonneg_left (neighbor_comparison hn hr hw hv h hs ht anti low hz hy) hs.le
  rw [mul_sub,mean_ev hs,←real_inner_smul_right,←smul_apply,scaled_average hs] at r
  exact sub_nonpos.mpr r

#print axioms averaged_inner
#print axioms average_portion
#print axioms centers_nonpositive
end PauliPrices

namespace PauliPrices
open Finset
variable {ι : Type*}

theorem paired_sum (H : Finset ι) (R : ι → ι → Prop) [DecidableRel R]
    (symm : ∀ i j, R i j → R j i)
    (w : ι → ℝ) (g : ι → ι → ℝ) :
    ∑ i ∈ H, ∑ j ∈ H.filter (R i), w i*w j*(g i j + g j i) =
      2*∑ i ∈ H, w i * ∑ j ∈ H.filter (R i),w j*g i j := by
  have swap : (∑ i ∈ H, ∑ j ∈ H.filter (R i),w i*w j*g j i) =
      ∑ i ∈ H, ∑ j ∈ H.filter (R i),w i*w j*g i j := by
    simp_rw [sum_filter]
    rw [sum_comm]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    by_cases t : R i j
    · rw [ite_eq_left t,ite_eq_left (symm i j t),mul_comm (w i)]
    · rw [ite_eq_right t,ite_eq_right (mt (symm j i) t)]
  simp_rw [mul_add,sum_add_distrib]
  rw [swap,←two_mul]
  simp_rw [mul_sum,mul_assoc]

theorem good_pair (H : Finset ι) (R : ι → ι → Prop) [DecidableRel R]
    (symm : ∀ i j, R i j → R j i) (w : ι → ℝ) (hw : ∀ i, 0<w i)
    (g : ι → ι → ℝ)
    (hs : ∀ i ∈ H, (∑ j ∈ H.filter (R i),w j*g i j) ≤ 0)
    (ne : ∃ i ∈ H, (H.filter (R i)).Nonempty) :
    ∃ i ∈ H, ∃ j ∈ H, R i j ∧ g i j+g j i≤0 := by
  by_contra! h
  have z := sum_nonpos (s:=H) fun i hi =>
    mul_nonpos_of_nonneg_of_nonpos (hw i).le (hs i hi)
  let f := fun i j => w i*w j*(g i j + g j i)
  have a : ∀ i ∈ H, ∀ j ∈ H.filter (R i), 0<f i j := by
    intro i hi j hj
    obtain ⟨hj,t⟩ := mem_filter.mp hj
    exact mul_pos (mul_pos (hw i) (hw j)) (h i hi j hj t)
  have pos : 0<∑ i ∈ H, ∑ j ∈ H.filter (R i), f i j := by
    refine sum_pos' (fun i hi => sum_nonneg (fun j hj => (a i hi j hj).le)) ?_
    obtain ⟨i,hi,hn⟩ := ne
    exact ⟨i,hi,sum_pos (a i hi) hn⟩
  unfold f at pos
  rw [paired_sum H R symm] at pos
  linarith

#print axioms paired_sum
#print axioms good_pair
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

def cross (P : ι → Op E) (i j : ι) : Prop := P j * P i ≠ P i * P j

noncomputable def around (P : ι → Op E) (S : Finset ι) (i : ι) : Finset ι := by
  classical
  exact S.filter (cross P i)

noncomputable def large (P : ι → Op E) (S : Finset ι) (v : E) : Finset ι := by
  classical
  exact S.filter (fun i => cut<ev (P i) v)

noncomputable def side (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (v : E) (i j : ι) := portion P w (around P S i) v (P i) (P j)

def AxisFails (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (v : E) : Prop :=
  ∀ i ∈ S, (around P S i).Nonempty →
    rate*(1+|ev (P i) v|)*mass w (around P S i) < ev (weighted P w (around P S i)) v

theorem cross_sym (P : ι → Op E) (i j : ι) (h : cross P i j) : cross P j i := Ne.symm h

theorem around_def {i j : ι} : j∈around P S i ↔ j∈S ∧ cross P i j := by
  classical
  simp [around]

theorem high_def {i : ι} : i∈large P S v ↔ i∈S ∧ cut<ev (P i) v := by
  classical
  simp [large]

theorem anti_near (hr : related P) (i : ι) :
    ∀ j∈around P S i, P j*P i= -(P i*P j) :=
  fun j hj => (hr.2 j i).resolve_left (around_def.mp hj).2

theorem high_neighbors {w : ι → ℝ} (hw : ∀ i, 0<w i)
    (fail : AxisFails P w S v) {i : ι} (hi : i ∈ S)
    (h : (around P S i).Nonempty) (he : cut≤ev (P i) v) :
    start<ev (average P w (around P S i)) v := by
  have pos := mass_pos hw h
  apply lt_of_mul_lt_mul_left _ pos.le
  rw [mean_ev pos,start_rate,mul_comm (mass w (around P S i))]
  apply lt_of_le_of_lt _ (fail i hi h)
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (by linarith [le_abs_self (ev (P i) v)]) rate_pos.le) pos.le

theorem high_exists {w : ι → ℝ} (hw : ∀ i, 0<w i)
    (fail : AxisFails P w S v) {i : ι} (hi : i∈S)
    (hn : (around P S i).Nonempty) (he : cut≤|ev (P i) v|) :
    ∃ j ∈ around P S i, cut<ev (P j) v := by
  by_contra! h
  have t := (fail i hi hn).trans_le (weighted_below P hw h)
  rw [mul_comm (mass w (around P S i)) cut] at t
  have u := lt_of_mul_lt_mul_right t (mass_pos hw hn).le
  have g := mul_le_mul_of_nonneg_left (add_le_add_right he 1) rate_pos.le
  linarith [start_rate,cut_start]

theorem exists_edge {w : ι → ℝ} (hw : ∀ i, 0<w i)
    (fail : AxisFails P w S v) (hc : ¬Together P S) :
    ∃ i∈large P S v,(around P (large P S v) i).Nonempty := by
  obtain ⟨j,hj,⟨k,hk,h0⟩,hm⟩ := choose_active hc v
  have hn : (around P S j).Nonempty := ⟨k,around_def.mpr ⟨hk,h0⟩⟩
  have hmax : ∀ i∈around P S j,ev (P i) v≤|ev (P j) v| := by
    intro i hi
    obtain ⟨hi,h⟩ := around_def.mp hi
    exact (le_abs_self _).trans (hm i hi h)
  have t0 := (fail j hj hn).trans_le (weighted_below P hw hmax)
  rw [mul_comm (mass w (around P S j)) |ev (P j) v|] at t0
  have c := lt_of_mul_lt_mul_right t0 (mass_pos hw hn).le
  have t : cut≤|ev (P j) v| := by
    unfold rate at c
    unfold cut
    linarith
  obtain ⟨i,hi,hi'⟩ := high_exists hw fail hj hn t
  obtain ⟨his,hij⟩ := around_def.mp hi
  have ne : (around P S i).Nonempty := ⟨j,around_def.mpr ⟨hj,cross_sym _ _ _ hij⟩⟩
  obtain ⟨l,hl,hl'⟩ := high_exists hw fail his ne (hi'.le.trans (le_abs_self _))
  exact ⟨i,high_def.mpr ⟨his,hi'⟩,l,around_def.mpr
    ⟨high_def.mpr ⟨(around_def.mp hl).1,hl'⟩,(around_def.mp hl).2⟩⟩

#print axioms cross_sym
#print axioms around_def
#print axioms high_def
#print axioms anti_near
#print axioms high_neighbors
#print axioms high_exists
#print axioms exists_edge
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

variable {w : ι → ℝ}

theorem incident_price (hr : related P) (hw : ∀ i, 0<w i)
    (hv : ‖v‖=1) (fail : AxisFails P w S v) {i : ι} (hi : i ∈ large P S v) :
    (∑ j ∈ around P (large P S v) i,w j*side P w S v i j) ≤ 0 := by
  have incl : around P (large P S v) i⊆around P S i := by
    intro j hj
    obtain ⟨a,b⟩ := around_def.mp hj
    exact around_def.mpr ⟨(high_def.mp a).1,b⟩
  rcases (around P (large P S v) i).eq_empty_or_nonempty with h|h
  · simp [h]
  have ne := h.mono incl
  have low : ∀ l∈around P S i,l∉around P (large P S v) i → ev (P l) v≤cut := by
    intro l hl hn
    obtain ⟨e,r⟩ := around_def.mp hl
    exact le_of_not_gt fun k => hn (around_def.mpr ⟨high_def.mpr ⟨e,k⟩,r⟩)
  obtain ⟨hi,t⟩ := high_def.mp hi
  exact centers_nonpositive (hr.1 i) hr hw hv incl (mass_pos hw ne)
    (anti_near hr i) low t.le (high_neighbors hw fail hi ne t.le)

theorem global_edge (hr : related P) (hw : ∀ i, 0<w i)
    (hv : ‖v‖=1) (fail : AxisFails P w S v) (hc : ¬Together P S) :
    ∃ i∈large P S v,∃ j∈large P S v,
       cross P i j ∧ side P w S v i j + side P w S v j i≤0 := by
  classical
  exact good_pair _ _ (cross_sym P) w hw (side P w S v)
    (fun _ hi => incident_price hr hw hv fail hi) (exists_edge hw fail hc)

#print axioms incident_price
#print axioms global_edge
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

noncomputable def turn (A B : Op E) := magic • (A+B)

theorem turn_ev (A B : Op E) (v : E) :
    ev (turn A B) v=magic*(ev A v+ev B v) := by
  simp only [ev,turn,smul_apply,add_apply,real_inner_smul_right,inner_add_right]

theorem turn_reflection (ha : Reflection A) (hb : Reflection B) (h : B*A= -(A*B)) :
    Reflection (turn A B) := by
  constructor
  · intro x y
    simp only [turn,smul_apply,add_apply,real_inner_smul_left,real_inner_smul_right,
      inner_add_left,inner_add_right]
    rw [ha.sym x y,hb.sym x y]
  · unfold turn
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,←sq,magic_sq,add_mul,mul_add,
      mul_add,h,ha.sq,hb.sq]
    rw [show (1:Op E)+ A*B+(-(A*B)+1)=1+1 by abel]
    rw [←two_smul ℝ (1:Op E),smul_smul]
    norm_num

theorem commutator_sum (hr : related P) (S : Finset ι) (w : ι → ℝ) (i : ι) :
    P i * weighted P w S - weighted P w S * P i =
      (P i * weighted P w (around P S i)) + (P i * weighted P w (around P S i)) := by
  let g := fun j => P i * (w j • P j) - (w j • P j) * P i
  have e : ∑ j ∈ around P S i,g j = ∑ j ∈ S,g j := by
    apply sum_subset (fun _ hj => (around_def.mp hj).1)
    intro j hj hn
    have c : P j * P i = P i * P j := by
      by_contra h
      exact hn (around_def.mpr ⟨hj,h⟩)
    unfold g
    rw [smul_mul_assoc,mul_smul_comm,c,sub_self]
  rw [weighted,mul_sum,sum_mul,←sum_sub_distrib]
  change (∑ j ∈ S,g j)=_
  rw [←e,weighted,mul_sum,←sum_add_distrib]
  apply sum_congr rfl
  intro j hj
  unfold g
  rw [smul_mul_assoc,mul_smul_comm,anti_near hr i j hj,smul_neg,sub_neg_eq_add]

theorem double_split {G U V : Op E} (ha : Reflection A) (hb : Reflection B)
    (h : B*A= -(A*B))
    (ea : A*G-G*A=A*U+A*U) (eb : B*G-G*B=B*V+B*V) :
    G-turn A B*G*turn A B=(U+B*A*U)+(V+A*B*V) := by
  have f : turn A B*G-G*turn A B = magic • ((A*U+A*U)+(B*V+B*V)) := by
    rw [turn,smul_mul_assoc,mul_smul_comm,←smul_sub,add_mul,mul_add,
      show A*G+B*G-(G*A+G*B)=(A*G-G*A)+(B*G-G*B) by abel,ea,eb]
  have q := congrArg (fun Z => turn A B * Z) f
  change turn A B*(turn A B*G-G*turn A B) = _ at q
  rw [mul_sub,←mul_assoc,(turn_reflection ha hb h).sq,one_mul,←mul_assoc] at q
  rw [q,turn,smul_mul_assoc,mul_smul_comm,smul_smul,←sq,magic_sq]
  have v : (A+B)*((A*U+A*U)+(B*V+B*V)) =
      (2:ℝ) • ((U+B*A*U)+(V+A*B*V)) := by
    simp only [mul_add,add_mul,←mul_assoc,ha.sq,hb.sq,one_mul,two_smul]
    abel
  rw [v,smul_smul]
  norm_num

#print axioms turn_ev
#print axioms turn_reflection
#print axioms commutator_sum
#print axioms double_split
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

theorem exp_sum (A B : Op E) (x : E) : ev (A+B) x = ev A x+ev B x := by
  rw [ev,ev,ev,add_apply,inner_add_right]
theorem exp_sub (A B : Op E) (x : E) : ev (A-B) x = ev A x-ev B x := by
  rw [ev,ev,ev,sub_apply,inner_sub_right]

theorem oriented_ev (ha : Reflection A) (hb : Reflection B)
    (h : B*A= -(A*B)) (U : Op E) (v : E) :
    ev (U+B*A*U) v= ev U v - ⟪B (A v),U v⟫_ℝ := by
  rw [exp_sum]
  change ev U v+⟪v,B (A (U v))⟫_ℝ=_
  rw [hb.sym,ha.sym]
  have t : A (B v)= -B (A v) := by
    rw [anti_action h,neg_neg]
  rw [t,inner_neg_left,sub_eq_add_neg]

theorem single_identity {G U : Op E} (hn : Reflection N)
    (h : N*G-G*N=N*U+N*U) (v : E) :
    ev G v-ev G (N v)=2*ev U v := by
  have s := congrArg (fun z => N*z) h
  change N*(N*G-G*N)=N*(N*U+N*U) at s
  rw [mul_sub,mul_add,←mul_assoc,←mul_assoc,←mul_assoc,hn.sq,one_mul,one_mul] at s
  rw [conjugate_ev hn,←exp_sub,s,exp_sum,two_mul]

theorem weighted_single (hr : related P) (S : Finset ι) (w : ι → ℝ) (i : ι)
    (ht : N=P i ∨ N= -(P i)) (v : E) :
    ev (weighted P w S) v-ev (weighted P w S) (N v)=
      2*ev (weighted P w (around P S i)) v := by
  have e := single_identity (hr.1 i) (commutator_sum hr S w i) v
  rcases ht with h|h
  · rw [h];exact e
  · rw [h,neg_apply,show ∀ A : Op E, ev A (-(P i v))=ev A (P i v) from by intro; simp [ev]]
    exact e

theorem weighted_double (hr : related P) (S : Finset ι) (w : ι → ℝ) {i j : ι}
    (h : cross P i j) (v : E) :
    ev (weighted P w S) v-ev (weighted P w S) (turn (P i) (P j) v) =
      side P w S v i j + side P w S v j i +
        (mass w (around P S i)+mass w (around P S j)) *
        (2*rate*(1-magic)*(1+ev (turn (P i) (P j)) v)) := by
  have e := (hr.2 j i).resolve_left h
  have f := (hr.2 i j).resolve_left (cross_sym _ _ _ h)
  have t := turn_reflection (hr.1 i) (hr.1 j) e
  rw [conjugate_ev t,←exp_sub,double_split (hr.1 i) (hr.1 j) e
    (commutator_sum hr S w i) (commutator_sum hr S w j),exp_sum,
    oriented_ev (hr.1 i) (hr.1 j) e,oriented_ev (hr.1 j) (hr.1 i) f,
    turn_ev]
  unfold side portion
  ring

#print axioms exp_sum
#print axioms exp_sub
#print axioms oriented_ev
#print axioms single_identity
#print axioms weighted_single
#print axioms weighted_double
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}

def Choice (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (N : Op E) (r : ℝ) : Prop :=
  (∃ i∈S, (around P S i).Nonempty ∧ (N=P i ∨ N= -(P i)) ∧ r=mass w (around P S i)) ∨
  (∃ i∈S, ∃ j∈S, cross P i j ∧ N=turn (P i) (P j) ∧
      r=(1-magic)*(mass w (around P S i)+mass w (around P S j)))

theorem choose_magic (hr : related P) {w : ι → ℝ} (hw : ∀ i, 0<w i)
    (hv : ‖v‖=1) (hc : ¬Together P S) :
    ∃ N : Op E, ∃ r : ℝ, Choice P w S N r ∧ Reflection N ∧ 0≤ev N v ∧
      ev (weighted P w S) v-ev (weighted P w S) (N v) ≤ 2*(1+ev N v)*rate*r := by
  by_cases hf : AxisFails P w S v
  · obtain ⟨i,hi,j,hj,h,t⟩ := global_edge hr hw hv hf hc
    have a := turn_reflection (hr.1 i) (hr.1 j) ((hr.2 j i).resolve_left h)
    have b : 0≤ev (turn (P i) (P j)) v := by
      rw [turn_ev]
      exact mul_nonneg magic_pos.le (add_nonneg
        (cut_pos.trans (high_def.mp hi).2).le (cut_pos.trans (high_def.mp hj).2).le)
    refine ⟨turn (P i) (P j),(1-magic)*(mass w (around P S i)+mass w (around P S j)),
      Or.inr ⟨i,(high_def.mp hi).1,j,(high_def.mp hj).1,h,rfl,rfl⟩,a,b,?_⟩
    rw [weighted_double hr S w h]
    linarith
  · unfold AxisFails at hf
    push Not at hf
    obtain ⟨i,hi,ha,hs⟩ := hf
    obtain ⟨N,hn,hnr,e⟩ := pick_sign (hr.1 i) v
    refine ⟨N,mass w (around P S i),Or.inl ⟨i,hi,ha,hn,rfl⟩,hnr,
      e.symm ▸ abs_nonneg _,?_⟩
    rw [weighted_single hr S w i hn,e]
    linarith

/-- One physical projection with a quantified reserve. The chosen axis
is a signed listed reflection or the H-axis of two anticommuting ones. -/
theorem extraction_step (hr : related P) {w : ι → ℝ} (hw : ∀ i, 0<w i)
    (ht : AtTop (weighted P w S) v) (hc : ¬Together P S) :
    ∃ N : Op E, ∃ r : ℝ, ∃ y : E,
      Choice P w S N r ∧ Reflection N ∧ 0≤ev N v ∧ ‖y‖=1 ∧ N y=y ∧
      y=‖v+N v‖⁻¹ • (v+N v) ∧
      energy P w S y ≤ energy P w S v + rate*r/2 := by
  obtain ⟨N,r,c,hn,b,k⟩ := choose_magic hr hw ht.1 hc
  obtain ⟨y,hy,yn,e,f⟩ := projected_drop hn (weight_sym hr w S) ht b
  rw [←e,mul_assoc (2*(1+ev N v)) rate r] at k
  have t := le_of_mul_le_mul_left k (by positivity)
  refine ⟨N,r,y,c,hn,b,hy,yn,f,?_⟩
  unfold energy
  linarith

theorem charge_recursion {e p s c d r : ℝ}
    (lift : s ≤ (327/200)*p-(127/200)*d)
    (post : p ≤ e + rate*r/2) (offset : c+r/2≤d) :
    s ≤ (327/200)*e-(127/200)*c := by
  unfold rate at post
  linarith

theorem promised_gap {e c s : ℝ} (h : 0≤c) (he : e≤27/100)
    (hs : s ≤ (327/200)*e-(127/200)*c) : s+171/20000≤9/20 := by linarith

#print axioms choose_magic
#print axioms extraction_step
#print axioms charge_recursion
#print axioms promised_gap
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}

def Leads (D : Submodule ℝ E) (A : Op E) (v : E) : Prop :=
  ‖v‖=1 ∧ v∈D ∧ ∀ z ∈ D, ev A z ≤ ev A v * ‖z‖^2

def Keeps (D : Submodule ℝ E) (P : ι → Op E) (S : Finset ι) : Prop :=
  ∀ i∈S, ∀ z∈D, P i z ∈ D

noncomputable def restrictTo (D : Submodule ℝ E) (N : Op E) : Submodule ℝ E :=
  D ⊓ LinearMap.ker (N-1 : Op E).toLinearMap

theorem mem_restrict {x : E} : x∈restrictTo D N ↔ x∈D ∧ N x=x := by
  unfold restrictTo
  simp [sub_eq_zero]

theorem restricted_top [FiniteDimensional ℝ E] (A : Op E)
    (hu : ‖v‖=1) (vh : v∈D) : ∃ y, Leads D A y := by
  let _ := FiniteDimensional.proper_real E
  have cont : Continuous (ev A) := continuous_id.inner (𝕜:=ℝ) A.continuous
  have sphere : ∀ y : E, y∈Metric.sphere (0:E) 1 ↔ ‖y‖=1 := by intro y;simp
  have hc : IsCompact (Metric.sphere (0:E) 1 ∩ (D : Set E)) :=
    (isCompact_sphere _ _).inter_right D.isClosed_of_finiteDimensional
  obtain ⟨y,hy,h⟩ := hc.exists_isMaxOn
    ⟨v,(sphere v).mpr hu,vh⟩ cont.continuousOn
  refine ⟨y,(sphere y).mp hy.1,hy.2,?_⟩
  intro z hz
  by_cases he : z=0
  · simp [he,ev]
  have pos := norm_pos_iff.mpr he
  have b := h (show ‖z‖⁻¹ • z ∈ Metric.sphere (0:E) 1 ∩ (D : Set E) from
    ⟨(sphere _).mpr (normalize_any z he),D.smul_mem _ hz⟩)
  change ev A (‖z‖⁻¹ • z) ≤ ev A y at b
  rw [ev_smul] at b
  field_simp at b
  linarith

theorem restricted_inner (h : Leads D A v) (ha : symmetric A) (z : E) (hz : z∈D) :
    ⟪v,A z⟫_ℝ=ev A v*⟪v,z⟫_ℝ := by
  have all : ∀ t : ℝ, t*((2*(ev A v*⟪v,z⟫_ℝ-⟪v,A z⟫_ℝ))+
      t*(ev A v*‖z‖^2-ev A z))≥0 := by
    intro t
    have a := h.2.2 (v+t • z) (D.add_mem h.2.1 (D.smul_mem t hz))
    rw [ev_add A ha,squared_norm,h.1] at a
    linarith
  linarith [constant_coeff _ _ all]

theorem restricted_drop (hn : Reflection N) (hs : symmetric A)
    (h : Leads D A v) (hnv : N v ∈ D) (hq : 0≤ev N v) :
    ∃ y : E, ‖y‖=1 ∧ N y=y ∧
      2*(1+ev N v)*(ev A v-ev A y)=ev A v-ev A (N v) ∧
      y = ‖v+N v‖⁻¹ • (v+N v) := by
  have n : ‖v+N v‖^2 = 2*(1+ev N v) := by
    rw [norm_add_sq_real,reflection_unit hn,h.1]
    unfold ev
    ring
  have nz : v+N v ≠ 0 := by
    intro hz
    rw [hz,norm_zero] at n
    linarith
  refine ⟨‖v+N v‖⁻¹ • (v+N v),normalize_any _ nz,?_,?_,rfl⟩
  · rw [map_smul,map_add,reflection_apply hn,add_comm v]
  · have e := norm_times_ev _ nz A
    rw [n] at e
    have f := ev_add A hs v (N v) 1
    rw [one_smul,restricted_inner h hs _ hnv] at f
    change ev A (v+N v) = ev A v+2*1*(ev A v*ev N v)+1^2*ev A (N v) at f
    linarith


#print axioms mem_restrict
#print axioms restricted_top
#print axioms restricted_inner
#print axioms restricted_drop
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
theorem impose_inside (hs : symmetric A) (hb : Reflection B)
    (h : A*B=B*A) (hbD : B v∈D) (ht : Leads D A v) :
    ∃ y, Leads D A y ∧ Aligned B y ∧ ∀ C : Op E, C*B=B*C → Aligned C v → Aligned C y := by
  obtain ⟨N,hN,hr,he⟩ := pick_sign hb v
  have hp : 0≤ev N v := he.symm ▸ abs_nonneg _
  have hnv : N v∈D := by
    rcases hN with hh|hh
    · rwa [hh]
    · rw [hh,neg_apply]
      exact D.neg_mem hbD
  obtain ⟨y,hy,hf,hc,hj⟩ := restricted_drop hr hs ht hnv hp
  have hyD : y∈D := hj.symm ▸ D.smul_mem _ (D.add_mem ht.2.1 hnv)
  rw [unchanged hr (commute_sign hN h),sub_self] at hc
  have u := sub_eq_zero.mp ((mul_eq_zero.mp hc).resolve_left (by positivity))
  refine ⟨y,⟨hy,hyD,?_⟩,aligned_sign hN hf,fun C e g =>
    preserve_signed hj (commute_sign hN e) g⟩
  intro z hz
  rw [←u]
  exact ht.2.2 z hz

theorem find_sector (hr : related P) (hs : symmetric A) (ht : Leads D A v)
    (hd : Keeps D P S) (hc : Together P S) (ha : ∀ i ∈ S, A * P i = P i * A) :
    ∃ y, Leads D A y ∧ ∀ i ∈ S, Aligned (P i) y := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨v,ht,by simp⟩
  | @insert j S hj ih =>
    have H : Together P S := fun i hi k hk =>
      hc i (mem_insert_of_mem hi) k (mem_insert_of_mem hk)
    obtain ⟨z,hz,hw⟩ := ih (fun i hi => hd i (mem_insert_of_mem hi)) H (fun i hi => ha i (mem_insert_of_mem hi))
    obtain ⟨y,hy,hm,hf⟩ := impose_inside hs (hr.1 j) (ha j (mem_insert_self _ _)) (hd j (mem_insert_self _ _) z hz.2.1) hz
    refine ⟨y,hy,?_⟩
    intro i hi
    rcases mem_insert.mp hi with rfl|h
    · exact hm
    · exact hf (P i) (hc i hi j (mem_insert_self _ _)) (hw i h)


theorem stays {r : ℝ} (hd : Keeps D P S)
    (c : Choice P w S N r) (hv : v∈D) : N v∈D := by
  rcases c with ⟨i,hi,_,h|h,_⟩|⟨i,hi,j,hj,_,h,_⟩
  · rw [h]
    exact hd i hi v hv
  · rw [h,neg_apply]
    exact D.neg_mem (hd i hi v hv)
  · rw [h,turn,smul_apply,add_apply]
    exact D.smul_mem _ (D.add_mem (hd i hi v hv) (hd j hj v hv))

theorem choose_step (hr : related P) (hw : ∀ i, 0<w i) (hd : Keeps D P S)
    (ht : Leads D (weighted P w S) v) (hc : ¬Together P S) :
    ∃ N : Op E, ∃ r : ℝ, ∃ y : E,
      Choice P w S N r ∧ Reflection N ∧ ‖y‖=1 ∧ y∈restrictTo D N ∧
      energy P w S y ≤ energy P w S v + rate*r/2 := by
  obtain ⟨N,r,c,hn,b,k⟩ := choose_magic hr hw ht.1 hc
  have H := stays hd c ht.2.1
  obtain ⟨y,hy,yn,e,f⟩ := restricted_drop hn (weight_sym hr w S) ht H b
  rw [←e,mul_assoc (2*(1+ev N v)) rate r] at k
  have t := le_of_mul_le_mul_left k (by positivity)
  have hz : y∈D := f.symm ▸ D.smul_mem _ (D.add_mem ht.2.1 H)
  refine ⟨N,r,y,c,hn,hy,mem_restrict.mpr ⟨hz,yn⟩,?_⟩
  unfold energy
  linarith

#print axioms impose_inside
#print axioms find_sector
#print axioms stays
#print axioms choose_step
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}

def exchange (A B : Op E) := A*B=B*A ∨ A*B= -(B*A)

theorem swap_exchange (h : exchange A B) : exchange B A := by
  rcases h with h|h
  · exact Or.inl h.symm
  · exact Or.inr (by rw [h,neg_neg])

theorem product_exchange (ha : exchange A N) (hb : exchange B N) :
    exchange (A*B) N := by
  rcases ha with ha|ha <;> rcases hb with hb|hb
  · left
    rw [mul_assoc,hb,←mul_assoc,ha,mul_assoc]
  · right
    rw [mul_assoc,hb,mul_neg,←mul_assoc,ha,mul_assoc]
  · right
    rw [mul_assoc,hb,←mul_assoc,ha,neg_mul,mul_assoc]
  · left
    rw [mul_assoc,hb,mul_neg,←mul_assoc,ha,neg_mul,neg_neg,mul_assoc]

theorem product_sign (ha : Reflection A) (hb : Reflection B) (h : A*B=B*A) :
    Reflection (A*B) := by
  constructor
  · intro x y
    change ⟪x,A (B y)⟫_ℝ=⟪A (B x),y⟫_ℝ
    rw [ha.sym,hb.sym,commute_action h x]
  · rw [mul_assoc,←mul_assoc B A B,h.symm,mul_assoc A B B,hb.sq,mul_one,ha.sq]

theorem one_sign : Reflection (1:Op E) := ⟨fun _ _ => rfl,one_mul _⟩

noncomputable def restWord (Z X A : Op E) : Op E := by
  classical
  exact if A*Z=Z*A then (if A*X=X*A then A else Z*A)
        else (if A*X=X*A then X*A else 1)

noncomputable def restGain (Z X A : Op E) : ℝ := by
  classical
  exact if A*Z=Z*A then (if A*X=X*A then 1 else magic)
        else (if A*X=X*A then magic else 0)

theorem rest_exchange {Z X : Op E} (hz : exchange Z N)
    (hx : exchange X N) (ha : exchange A N) : exchange (restWord Z X A) N := by
  classical
  unfold restWord
  split_ifs
  · exact ha
  · exact product_exchange hz ha
  · exact product_exchange hx ha
  · left;rw [one_mul,mul_one]

theorem rest_reflect {Z X : Op E} (hz : Reflection Z)
    (hx : Reflection X) (ha : Reflection A) : Reflection (restWord Z X A) := by
  classical
  unfold restWord
  split_ifs with h g k
  · exact ha
  · exact product_sign hz ha h.symm
  · exact product_sign hx ha k.symm
  · exact one_sign

theorem next_signs (hr : related P) (i j : ι) :
    related (fun l => restWord (P i) (P j) (P l)) := by
  refine ⟨fun l => rest_reflect (hr.1 i) (hr.1 j) (hr.1 l),?_⟩
  intro k l
  apply rest_exchange
  · exact swap_exchange (rest_exchange (hr.2 _ _) (hr.2 _ _) (hr.2 _ _))
  · exact swap_exchange (rest_exchange (hr.2 _ _) (hr.2 _ _) (hr.2 _ _))
  · exact swap_exchange (rest_exchange (hr.2 _ _) (hr.2 _ _) (hr.2 _ _))

theorem gain_bounds (Z X A : Op E) :
    0≤restGain Z X A ∧ restGain Z X A≤1 := by
  classical
  unfold restGain
  split_ifs <;> constructor <;> linarith [magic_pos,magic_hi]

#print axioms swap_exchange
#print axioms product_exchange
#print axioms product_sign
#print axioms one_sign
#print axioms rest_exchange
#print axioms rest_reflect
#print axioms next_signs
#print axioms gain_bounds
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {Z X : Op E}

theorem unchecked_flip (h : A*B= -(B*A)) : B*A= -(A*B) := by rw [h,neg_neg]

theorem phase_product (e : Z*X= -(X*Z)) (h : A*X= -(X*A)) :
    Z*A*X=X*(Z*A) := by rw [mul_assoc,h,mul_neg,←mul_assoc,e,neg_mul,neg_neg,mul_assoc]

theorem commute_middle (h : A*Z=Z*A) : Z*A*Z=Z*(Z*A) := by
  rw [mul_assoc,h]

theorem both_sides (e : Z*X= -(X*Z)) (hz : exchange A Z) (hx : exchange A X) :
    restWord Z X A * Z = Z * restWord Z X A ∧
    restWord Z X A * X = X * restWord Z X A := by
  classical
  unfold restWord
  split_ifs with z x x
  · exact ⟨z,x⟩
  · exact ⟨commute_middle z,phase_product e (hx.resolve_left x)⟩
  · exact ⟨phase_product (unchecked_flip e) (hz.resolve_left z),commute_middle x⟩
  · simp

theorem through_turn (e : Z*X= -(X*Z)) (hz : exchange A Z) (hx : exchange A X) :
    restWord Z X A * turn Z X= turn Z X * restWord Z X A := by
  obtain ⟨a,b⟩ := both_sides e hz hx
  rw [turn,mul_smul_comm,smul_mul_assoc,mul_add,add_mul,a,b]

theorem signed_preservation {U : Finset ι} {i : ι} (hn : N=P i ∨ N= -(P i))
    (hd : Keeps D P S) (hu : U⊆keep P S i) : Keeps (restrictTo D N) P U := by
  intro j hj x h
  obtain ⟨hx,he⟩ := mem_restrict.mp h
  obtain ⟨h0,h1⟩ := keep_def.mp (hu hj)
  refine mem_restrict.mpr ⟨hd j h0 x hx,?_⟩
  rw [←commute_action (commute_sign hn h1),he]

theorem turned_preservation {U : Finset ι} {i j : ι} (hr : related P)
    (hd : Keeps D P S) (hi : i∈S) (hj : j∈S)
    (e : P i * P j = -(P j * P i)) (hu : U⊆S) :
    Keeps (restrictTo D (turn (P i) (P j)))
      (fun l => restWord (P i) (P j) (P l)) U := by
  classical
  intro l hl x h
  obtain ⟨hx,he⟩ := mem_restrict.mp h
  refine mem_restrict.mpr ⟨?_,?_⟩
  · have a := hd l (hu hl) x hx
    change restWord (P i) (P j) (P l) x ∈ D
    unfold restWord
    split_ifs
    · exact a
    · exact hd i hi _ a
    · exact hd j hj _ a
    · exact hx
  · rw [←commute_action (through_turn e (hr.2 l i) (hr.2 l j)),he]

#print axioms unchecked_flip
#print axioms phase_product
#print axioms commute_middle
#print axioms both_sides
#print axioms through_turn
#print axioms signed_preservation
#print axioms turned_preservation
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {Z X : Op E}

theorem at_magic (hz : Reflection Z) (hx : Reflection X) (he : turn Z X v=v) (A : Op E) :
    ev A v = magic * (ev (Z*A) v + ev (X*A) v) := by
  have u := congrArg (fun y => ⟪y,A v⟫_ℝ) he
  change ⟪turn Z X v,A v⟫_ℝ=ev A v at u
  rw [turn,smul_apply,add_apply,real_inner_smul_left,inner_add_left,
    ←hz.sym,←hx.sym] at u
  exact u.symm

theorem anti_ev_zero (ha : Reflection A) (hz : Reflection Z)
    (he : A * Z ≠ Z * A) (h : exchange A Z) (v : E) : ev (Z*A) v=0 := by
  change ⟪v,Z (A v)⟫_ℝ=0
  rw [hz.sym]
  exact inner_cancel hz ha (unchecked_flip (h.resolve_left he)) v

theorem word_scale (hz : Reflection Z) (hx : Reflection X) (ha : Reflection A)
    (z : exchange A Z) (x : exchange A X) (he : turn Z X v=v) :
    ev A v=restGain Z X A*ev (restWord Z X A) v := by
  classical
  have k := at_magic hz hx he A
  unfold restGain restWord
  split_ifs with p q q
  · rw [one_mul]
  · rw [anti_ev_zero ha hx q x v,add_zero] at k
    exact k
  · rw [anti_ev_zero ha hz p z v,zero_add] at k
    exact k
  · rw [anti_ev_zero ha hz p z v,anti_ev_zero ha hx q x v] at k
    linarith

theorem pivot_removed (hz : Reflection Z) (h : X*Z≠Z*X) :
    restWord Z X Z = 1 := by
  unfold restWord
  simp [Ne.symm h,hz.sq]

theorem individual_reserve (P : ι → Op E) (i j l : ι) (c : ℝ) (hc : 0≤c)
    [Decidable (cross P i l)] [Decidable (cross P j l)] :
    (1-magic)*((if cross P i l then c else 0)+(if cross P j l then c else 0)) ≤
      c*(1-restGain (P i) (P j) (P l)) := by
  classical
  by_cases a : cross P i l <;> by_cases b : cross P j l
  · rw [ite_eq_left a,ite_eq_left b]
    unfold restGain
    rw [ite_eq_right a,ite_eq_right b]
    linarith [mul_le_mul_of_nonneg_right magic_lo hc]
  · rw [ite_eq_left a,ite_eq_right b]
    unfold restGain
    rw [ite_eq_right a,ite_eq_left (not_not.mp b)]
    exact le_of_eq (by ring)
  · rw [ite_eq_right a,ite_eq_left b]
    unfold restGain
    rw [ite_eq_left (not_not.mp a),ite_eq_right b]
    exact le_of_eq (by ring)
  · rw [ite_eq_right a,ite_eq_right b]
    unfold restGain
    rw [ite_eq_left (not_not.mp a),ite_eq_left (not_not.mp b)]
    exact le_of_eq (by ring)

#print axioms at_magic
#print axioms anti_ev_zero
#print axioms word_scale
#print axioms pivot_removed
#print axioms individual_reserve
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}

noncomputable def remain (R : ι → Op E) (g : ι → ℝ) (S : Finset ι) : Finset ι := by
  classical
  exact S.filter (fun l => 0<g l ∧ R l≠1)

noncomputable def prices (w g : ι → ℝ) (l : ι) := if 0<g l then w l*g l else w l

noncomputable def debit (S : Finset ι) (w g : ι → ℝ) :=
  ∑ i∈S, w i*(1-g i)

theorem membership {i : ι} : i∈remain R g S ↔ i∈S ∧ 0<g i ∧ R i≠1 := by
  classical
  simp [remain]

theorem remain_subset (R : ι → Op E) (g : ι → ℝ) (S : Finset ι) : remain R g S ⊆ S :=
  fun _ hi => (membership.mp hi).1

theorem price_pos (hw : ∀ i, 0<w i) (g : ι → ℝ) : ∀ i,0<prices w g i := by
  intro i
  unfold prices
  split_ifs with h
  · exact mul_pos (hw i) h
  · exact hw i

theorem ev_one (hv : ‖v‖=1) : ev (1:Op E) v=1 := by
  change ⟪v,v⟫_ℝ=1
  rw [real_inner_self_eq_norm_sq,hv,one_pow]

theorem sum_energy (P : ι → Op E) (w : ι → ℝ) (S : Finset ι) (v : E) :
    2*energy P w S v = ∑ i∈S,w i*(1-ev (P i) v) := by
  rw [energy,weight_ev]
  simp_rw [mul_sub,mul_one]
  rw [sum_sub_distrib]
  ring

theorem residual_energy (w : ι → ℝ) (hv : ‖v‖=1)
    (hg : ∀ i∈S,0≤g i) (he : ∀ i∈S, ev (P i) v=g i*ev (R i) v) :
    energy P w S v=debit S w g/2+energy R (prices w g) (remain R g S) v := by
  have keep : (∑ i∈remain R g S, prices w g i*(1-ev (R i) v))=
      ∑ i∈S,w i*g i*(1-ev (R i) v) := by
    calc
      _ = ∑ i∈remain R g S,w i*g i*(1-ev (R i) v) := by
        apply sum_congr rfl
        intro i hi
        rw [prices,ite_eq_left (membership.mp hi).2.1]
      _ = _ := by
        apply sum_subset (remain_subset R g S)
        intro i hi hn
        by_cases k : 0<g i
        · have e : R i=1 := by
            by_contra h
            exact hn (membership.mpr ⟨hi,k,h⟩)
          rw [e,ev_one hv,sub_self,mul_zero]
        · rw [le_antisymm (le_of_not_gt k) (hg i hi),mul_zero,zero_mul]
  have s : 2*energy P w S v=debit S w g+2*energy R (prices w g) (remain R g S) v := by
    rw [sum_energy,sum_energy,keep,debit,←sum_add_distrib]
    apply sum_congr rfl
    intro i hi
    rw [he i hi]
    ring
  linarith

#print axioms membership
#print axioms remain_subset
#print axioms price_pos
#print axioms ev_one
#print axioms sum_energy
#print axioms residual_energy
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}

noncomputable def axisGain (P : ι → Op E) (i l : ι) : ℝ := by
  classical
  exact if cross P i l then 0 else 1

noncomputable def pairGain (P : ι → Op E) (i j l : ι) :=
  restGain (P i) (P j) (P l)

noncomputable def pairNext (P : ι → Op E) (i j l : ι) :=
  restWord (P i) (P j) (P l)

theorem single_debit (P : ι → Op E) (S : Finset ι) (w : ι → ℝ) (i : ι) :
    debit S w (axisGain P i) = mass w (around P S i) := by
  classical
  rw [debit,mass,around,sum_filter]
  apply sum_congr rfl
  intro j _
  unfold axisGain
  split_ifs <;> simp

theorem double_debit (P : ι → Op E) (S : Finset ι) (hw : ∀ i, 0<w i) (i j : ι) :
    (1-magic)*(mass w (around P S i)+mass w (around P S j)) ≤ debit S w (pairGain P i j) := by
  classical
  unfold mass around debit pairGain
  rw [sum_filter,sum_filter,←sum_add_distrib,mul_sum]
  exact sum_le_sum (fun l _ => individual_reserve P i j l (w l) (hw l).le)

theorem axis_included (P : ι → Op E) (S : Finset ι) (i : ι) :
    remain P (axisGain P i) S ⊆ keep P S i := by
  classical
  intro l hl
  obtain ⟨ha,hb,_⟩ := membership.mp hl
  apply keep_def.mpr
  refine ⟨ha,?_⟩
  by_contra t
  have c : cross P i l := t
  rw [axisGain,ite_eq_left c] at hb
  exact (lt_irrefl _ hb)

theorem axis_smaller {i : ι} (h : (around P S i).Nonempty) :
    remain P (axisGain P i) S ⊂ S := by
  obtain ⟨l,hl⟩ := h
  obtain ⟨a,b⟩ := around_def.mp hl
  exact ⟨remain_subset _ _ _,fun sub =>
    b (keep_def.mp (axis_included P S i (sub a))).2⟩

theorem pair_smaller (hr : related P) {i j : ι} (hi : i∈S) (h : cross P i j) :
    remain (pairNext P i j) (pairGain P i j) S ⊂ S := by
  exact ⟨remain_subset _ _ _,fun sub =>
    (membership.mp (sub hi)).2.2 (pivot_removed (hr.1 i) h)⟩

theorem axis_mean (hr : related P) {i : ι}
    (hn : N=P i ∨ N= -(P i)) (hf : Reflection N) (hx : N v=v) (l : ι) :
    ev (P l) v = axisGain P i l*ev (P l) v := by
  classical
  unfold axisGain
  split_ifs with h
  · rw [zero_mul]
    exact annihilated hf (anti_sign hn ((hr.2 l i).resolve_left h)) (Or.inl hx)
  · rw [one_mul]

#print axioms single_debit
#print axioms double_debit
#print axioms axis_included
#print axioms axis_smaller
#print axioms pair_smaller
#print axioms axis_mean
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}

/-- At a terminal node all listed tests have definite signs. An axis
or pair node records one additional definite value and continues on
the residual word list, which is determined solely by the indices. -/
inductive Readable : (ι → Op E) → Finset ι → E → Prop where
  | terminal {P : ι → Op E} {S : Finset ι} {y : E} (hc : Together P S)
      (h : ∀ i ∈ S, Aligned (P i) y) : Readable P S y
  | single {P : ι → Op E} {S : Finset ι} {y : E} {i : ι}
      (hi : i∈S) (ne : (around P S i).Nonempty) (h : Aligned (P i) y)
      (next : Readable P (remain P (axisGain P i) S) y) : Readable P S y
  | double {P : ι → Op E} {S : Finset ι} {y : E} {i j : ι}
      (hi : i∈S) (hj : j∈S) (e : cross P i j) (h : turn (P i) (P j) y=y)
      (next : Readable (pairNext P i j) (remain (pairNext P i j) (pairGain P i j) S) y) :
      Readable P S y

structure ValidStep (D : Submodule ℝ E) (P : ι → Op E) (w : ι → ℝ) (S : Finset ι)
    (N : Op E) (r : ℝ) (R : ι → Op E) (g : ι → ℝ) : Prop where
  valid : related R
  smaller : remain R g S ⊂ S
  stable : Keeps (restrictTo D N) R (remain R g S)
  debit_le : r ≤ debit S w g
  energy_eq : ∀ y ∈ restrictTo D N, ‖y‖=1 →
    energy P w S y = debit S w g/2+energy R (prices w g) (remain R g S) y
  extend : ∀ y ∈ restrictTo D N, Readable R (remain R g S) y → Readable P S y

theorem make_step (hr : related P) (hw : ∀ i, 0<w i)
    (hd : Keeps D P S) (c : Choice P w S N r) (hn : Reflection N) :
    ∃ R g, ValidStep D P w S N r R g := by
  classical
  rcases c with ⟨i,hi,ne,h,eq⟩|⟨i,hi,j,hj,e,h,eq⟩
  · refine ⟨P,axisGain P i,hr,axis_smaller ne,
      signed_preservation h hd (axis_included P S i),?_,?_,?_⟩
    · rw [single_debit,eq]
    · intro y hy hv
      apply residual_energy w hv
      · intro l _
        unfold axisGain
        split_ifs <;> norm_num
      · intro l _
        exact axis_mean hr h hn (mem_restrict.mp hy).2 l
    · intro y hy
      exact Readable.single hi ne (aligned_sign h (mem_restrict.mp hy).2)
  · subst N
    refine ⟨pairNext P i j,pairGain P i j,next_signs hr i j,pair_smaller hr hi e,
      turned_preservation hr hd hi hj ((hr.2 i j).resolve_left (cross_sym _ _ _ e))
        (remain_subset _ _ _),?_,?_,?_⟩
    · rw [eq]
      exact double_debit P S hw i j
    · intro y hy hv
      apply residual_energy w hv
      · intro l _
        exact (gain_bounds (P i) (P j) (P l)).1
      · intro l _
        exact word_scale (hr.1 i) (hr.1 j) (hr.1 l) (hr.2 l i) (hr.2 l j)
          (mem_restrict.mp hy).2
    · intro y hy
      exact Readable.double hi hj e (mem_restrict.mp hy).2

#print axioms make_step
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}

theorem energy_nonnegative (hr : related P) (hw : ∀ i, 0<w i) (S : Finset ι)
    (hv : ‖v‖=1) : 0≤energy P w S v := by
  have h : 0≤∑ i∈S,w i*(1-ev (P i) v) :=
    sum_nonneg (fun i _ => mul_nonneg (hw i).le
      (sub_nonneg.mpr ((le_abs_self _).trans (ev_le_one (hr.1 i) v hv))))
  rw [←sum_energy] at h
  linarith

theorem energy_optimal (h : Leads D (weighted P w S) v) {y : E}
    (hy : y∈D) (hu : ‖y‖=1) : energy P w S v≤energy P w S y := by
  have t := h.2.2 y hy
  rw [hu,one_pow,mul_one] at t
  unfold energy
  linarith

theorem next_energy (step : ValidStep D P w S N r R g)
    {x y : E} (hx : x∈restrictTo D N) (hu : ‖x‖=1)
    (hy : y∈restrictTo D N) (ht : ‖y‖=1)
    (e : energy P w S x≤energy P w S v+rate*r/2)
    (a : energy R (prices w g) (remain R g S) y ≤
      (327/200)*energy R (prices w g) (remain R g S) x) :
    energy P w S y ≤ (327/200)*energy P w S v := by
  rw [step.energy_eq x hx hu] at e
  rw [step.energy_eq y hy ht]
  unfold rate at e
  linarith [step.debit_le]

/-- Analytic certificate theorem on an invariant subspace. No assumption on
the number or pattern of anticommuting terms. -/
theorem within_subspace [FiniteDimensional ℝ E] (P : ι → Op E) (w : ι → ℝ)
    (S : Finset ι) (D : Submodule ℝ E) (hr : related P) (hw : ∀ i, 0<w i)
    (hd : Keeps D P S) (x : E) (hx : x∈D) (hu : ‖x‖=1) :
    ∃ y ∈ D, ‖y‖=1 ∧ Readable P S y ∧ energy P w S y ≤ (327/200)*energy P w S x := by
  classical
  induction S using Finset.strongInductionOn generalizing D P w x with
  | _ S ih =>
    obtain ⟨v,hv⟩ := restricted_top (weighted P w S) hu hx
    by_cases hc : Together P S
    · obtain ⟨y,hy,hs⟩ := find_sector hr (weight_sym hr w S) hv hd hc
        (fun j hj => commute_weight w (fun i hi => hc i hi j hj))
      refine ⟨y,hy.2.1,hy.1,Readable.terminal hc hs,?_⟩
      linarith [energy_optimal hy hx hu,energy_nonnegative hr hw S hu]
    obtain ⟨N,r,z,c,hN,hz,ht,e⟩ := choose_step hr hw hd hv hc
    obtain ⟨R,g,step⟩ := make_step hr hw hd c hN
    obtain ⟨y,hy,hunit,cert,good⟩ := ih _ step.smaller R (prices w g)
      (restrictTo D N) step.valid (price_pos hw g) step.stable z ht hz
    refine ⟨y,(mem_restrict.mp hy).1,hunit,step.extend y hy cert,?_⟩
    linarith [next_energy step ht hz hy hunit e good,energy_optimal hv hx hu]

theorem universal_certificate [FiniteDimensional ℝ E] (hr : related P)
    (hw : ∀ i, 0<w i) (S : Finset ι) (v : E) (hv : ‖v‖=1) :
    ∃ y : E, ‖y‖=1 ∧ Readable P S y ∧ energy P w S y ≤ (327/200)*energy P w S v := by
  obtain ⟨y,_,h⟩ := within_subspace P w S ⊤ hr hw
    (fun _ _ _ _ => Submodule.mem_top) v Submodule.mem_top hv
  exact ⟨y,h⟩

theorem yes_case [FiniteDimensional ℝ E] (hr : related P)
    (hw : ∀ i, 0<w i) (S : Finset ι) (v : E) (hv : ‖v‖=1)
    (h : energy P w S v ≤ 27/100) :
    ∃ y : E, ‖y‖=1 ∧ Readable P S y ∧ energy P w S y ≤ 8829/20000 := by
  obtain ⟨y,hy,hc,e⟩ := universal_certificate hr hw S v hv
  exact ⟨y,hy,hc,by linarith⟩

#print axioms energy_nonnegative
#print axioms energy_optimal
#print axioms next_energy
#print axioms within_subspace
#print axioms universal_certificate
#print axioms yes_case
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}

def Digit (n : ℕ) (t : ℝ) : Prop := t=0 ∨ ∃ j : ℕ, j≤n ∧ |t|=magic^j

theorem digit_unit (n : ℕ) {t : ℝ} (h : t=1 ∨ t= -1) : Digit n t := by
  right
  refine ⟨0,Nat.zero_le _,?_⟩
  rcases h with h|h <;> simp [h]

theorem digit_step {n m : ℕ} {t c : ℝ} (lt : n<m) (hd : Digit n t)
    (hc : c=1 ∨ c=magic) : Digit m (c*t) := by
  rcases hd with h|⟨j,hj,e⟩
  · left; rw [h,mul_zero]
  right
  rw [abs_mul]
  rcases hc with rfl|rfl
  · exact ⟨j,hj.trans lt.le,by rw [abs_one,one_mul,e]⟩
  · exact ⟨j+1,Nat.succ_le_of_lt (lt_of_le_of_lt hj lt),
      by rw [abs_of_pos magic_pos,e,pow_succ,mul_comm]⟩

theorem restore_digit (hv : ‖v‖=1)
    (lt : remain R g S⊂S)
    (small : ∀ j∈remain R g S, Digit (remain R g S).card (ev (R j) v))
    {i : ι} (hi : i∈S)
    (prices : g i=0 ∨ g i=1 ∨ g i=magic)
    (eq : ev (P i) v=g i*ev (R i) v) : Digit S.card (ev (P i) v) := by
  rw [eq]
  rcases prices with h|h
  · left; rw [h,zero_mul]
  apply digit_step (card_lt_card lt) _ h
  by_cases f : R i=1
  · rw [f,ev_one hv]
    exact digit_unit _ (Or.inl rfl)
  · have p : 0<g i := by rcases h with h|h <;> rw [h] <;> linarith [magic_pos]
    exact small i (membership.mpr ⟨hi,p,f⟩)

theorem digit_gain (Z X A : Op E) :
    restGain Z X A=0 ∨ restGain Z X A=1 ∨ restGain Z X A=magic := by
  classical
  unfold restGain
  split_ifs <;> simp

theorem exact_values (t : Readable P S v) (hr : related P) (hv : ‖v‖=1) :
    ∀ i∈S, Digit S.card (ev (P i) v) := by
  induction t with
  | terminal _ h =>
    exact fun i hi => digit_unit _ (aligned_unit hv (h i hi))
  | @single P S y i _ h align _ ih =>
    intro l hl
    have u := ih hr hv
    apply restore_digit hv (axis_smaller h) u hl
    · classical
      unfold axisGain
      split_ifs <;> simp
    · rcases align with a|a
      · exact axis_mean hr (Or.inl rfl) (hr.1 i) a l
      · exact axis_mean hr (Or.inr rfl) (reflection_neg (hr.1 i))
          (by rw [neg_apply,a,neg_neg]) l
  | @double P S y i j hi _ he h _ ih =>
    intro l hl
    exact restore_digit hv (pair_smaller hr hi he) (ih (next_signs hr i j) hv)
      hl (digit_gain _ _ _) (word_scale (hr.1 i) (hr.1 j) (hr.1 l)
        (hr.2 l i) (hr.2 l j) h)

#print axioms digit_unit
#print axioms digit_step
#print axioms restore_digit
#print axioms digit_gain
#print axioms exact_values
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}

structure Catalog (L : Op E → Prop) : Prop where
  one : L 1
  neg : ∀ A, L A→L (-A)
  prod : ∀ A B, L A→L B→A*B=B*A→L (A*B)

inductive Slot (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] where
  | pin (A : Op E)
  | plane (A B : Op E)

def Parallel (N : Op E) : Slot E → Prop
  | .pin A => A*N=N*A
  | .plane A B => A*N=N*A ∧ B*N=N*B

def Fixed (v : E) : Slot E → Prop
  | .pin A => A v=v
  | .plane A B => turn A B v=v

def Respects (q : List (Slot E)) (N : Op E) := ∀ x∈q,Parallel N x
def Fits (q : List (Slot E)) (v : E) := ∀ x∈q,Fixed v x

inductive Legal (L : Op E → Prop) : List (Slot E) → Prop where
  | nil : Legal L []
  | pin {A : Op E} {q : List (Slot E)} (a : L A) (h : Reflection A)
      (t : Respects q A) (l : Legal L q) : Legal L (.pin A :: q)
  | plane {A B : Op E} {q : List (Slot E)} (a : L A) (b : L B)
      (ha : Reflection A) (hb : Reflection B) (d : A*B= -(B*A))
      (x : Respects q A) (z : Respects q B) (l : Legal L q) :
      Legal L (.plane A B :: q)

structure Transcript (L : Op E → Prop) (P : ι → Op E) (S : Finset ι)
    (v : E) (q : List (Slot E)) : Prop where
  short : q.length≤S.card
  legal : Legal L q
  fits : Fits q v
  keeps : ∀ N : Op E, (∀ i∈S, P i*N=N*P i) → Respects q N
  determines : ∀ y, ‖y‖=1 → Fits q y → ∀ i∈S, ev (P i) y=ev (P i) v

theorem fits_add {a : Slot E} {q : List (Slot E)} :
    Fits (a::q) v ↔ Fixed v a ∧ Fits q v := by
  simp [Fits]

theorem respects_add {a : Slot E} {q : List (Slot E)} :
    Respects (a::q) N ↔ Parallel N a ∧ Respects q N := by
  simp [Respects]

theorem sign_for (h : Aligned A v) (ha : Reflection A) (L : Op E → Prop)
    (hl : Catalog L) (e : L A) :
    ∃ N, (N=A ∨ N= -A) ∧ L N ∧ Reflection N ∧ N v=v := by
  rcases h with h|h
  · exact ⟨A,Or.inl rfl,e,ha,h⟩
  · exact ⟨-A,Or.inr rfl,hl.neg _ e,reflection_neg ha,by rw [neg_apply,h,neg_neg]⟩

theorem equal_sign {z : E} (h : N=A ∨ N= -A) (hv : ‖v‖=1) (hz : ‖z‖=1)
    (he : N v=v) (hp : N z=z) : ev A z=ev A v := by
  have e : ev N z=ev N v := by
    rw [ev,ev,hp,he,real_inner_self_eq_norm_sq,real_inner_self_eq_norm_sq,hv,hz]
  rcases h with h|h
  · rwa [h] at e
  · rw [h] at e
    simpa [ev] using e

#print axioms fits_add
#print axioms respects_add
#print axioms sign_for
#print axioms equal_sign
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}
variable {L : Op E → Prop} {q : List (Slot E)} {T : Finset ι}

theorem grow_pin {i : ι} (hi : i∈S)
    (hs : N=P i ∨ N= -(P i)) (hn : Reflection N) (hl : L N) (hv : N v=v)
    (sub : T⊂S) (old : Transcript L P T v q) (comm : ∀ j∈T, P j*P i=P i*P j)
    (gone : ∀ y : E, ‖y‖=1 → N y=y → ∀ j∈S, j∉T → ev (P j) y=ev (P j) v) :
    Transcript L P S v (.pin N::q) := by
  have protect : Respects q N := old.keeps N (fun j hj => commute_sign hs (comm j hj))
  refine ⟨?_,Legal.pin hl hn protect old.legal,fits_add.mpr ⟨hv,old.fits⟩,?_,?_⟩
  · exact Nat.succ_le_of_lt (lt_of_le_of_lt old.short (card_lt_card sub))
  · intro A h
    apply respects_add.mpr
    refine ⟨?_,old.keeps A (fun j hj => h j (sub.1 hj))⟩
    exact (commute_sign hs (h i hi).symm).symm
  · intro y hy h j hj
    obtain ⟨a,b⟩ := fits_add.mp h
    by_cases c : j∈T
    · exact old.determines y hy b j c
    · exact gone y hy a j hj c

theorem commuting_record (cat : Catalog L) (hr : related P) (hv : ‖v‖=1)
    (hw : ∀ i∈S,L (P i)) (h : Together P S) (a : ∀ i∈S, Aligned (P i) v) :
    ∃ q : List (Slot E), Transcript L P S v q := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    exact ⟨[],by
      refine ⟨by simp,Legal.nil,?_,?_,?_⟩
      · simp [Fits]
      · simp [Respects]
      · simp⟩
  | @insert i S hi ih =>
    obtain ⟨q,p⟩ := ih (fun j hj => hw j (mem_insert_of_mem hj))
      (fun k hk l hl => h k (mem_insert_of_mem hk) l (mem_insert_of_mem hl))
      (fun k hk => a k (mem_insert_of_mem hk))
    obtain ⟨N,hs,hl,hn,hv0⟩ := sign_for (a i (mem_insert_self _ _)) (hr.1 i) L cat
      (hw i (mem_insert_self _ _))
    refine ⟨.pin N::q,grow_pin (mem_insert_self _ _) hs hn hl hv0
      (ssubset_insert hi) p (fun j hj => h j (mem_insert_of_mem hj) i (mem_insert_self _ _)) ?_⟩
    intro y hy ha j hj h0
    rcases mem_insert.mp hj with rfl|c
    · exact equal_sign hs hv hy hv0 ha
    · exact (h0 c).elim

theorem match_rows {y : E} (hv : ‖v‖=1) (hy : ‖y‖=1)
    (p : Transcript L R (remain R g S) v q) (h : Fits q y)
    (l : ι) (hl : l∈S) (he : 0≤g l)
    (ev0 : ev (P l) v=g l*ev (R l) v) (ev1 : ev (P l) y=g l*ev (R l) y) :
    ev (P l) y=ev (P l) v := by
  rw [ev0,ev1]
  rcases lt_or_eq_of_le he with d|d
  · by_cases e : R l=1
    · rw [e,ev_one hv,ev_one hy]
    · rw [p.determines y hy h l (membership.mpr ⟨hl,d,e⟩)]
  · rw [←d,zero_mul,zero_mul]

#print axioms grow_pin
#print axioms commuting_record
#print axioms match_rows
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}
variable {L : Op E → Prop} {q : List (Slot E)} {T : Finset ι}

theorem catalog_step (cat : Catalog L)
    {i j k : ι} (a : L (P i)) (b : L (P j)) (c : L (P k)) :
    L (pairNext P i j k) := by
  classical
  unfold pairNext restWord
  split_ifs with x y y
  · exact c
  · exact cat.prod _ _ a c x.symm
  · exact cat.prod _ _ b c y.symm
  · exact cat.one

theorem comm_prod (ha : A*N=N*A) (hb : B*N=N*B) : A*B*N=N*(A*B) := by
  rw [mul_assoc,hb,←mul_assoc,ha,mul_assoc]

theorem unaffected {i j k : ι}
    (a : P i*N=N*P i) (b : P j*N=N*P j) (c : P k*N=N*P k) :
    pairNext P i j k*N=N*pairNext P i j k := by
  classical
  unfold pairNext restWord
  split_ifs
  · exact c
  · exact comm_prod a c
  · exact comm_prod b c
  · simp

theorem grow_plane (hr : related P) (hv : ‖v‖=1) (hw : ∀ i∈S,L (P i))
    {i j : ι} (hi : i∈S) (hj : j∈S) (e : cross P i j)
    (h : turn (P i) (P j) v=v)
    (p : Transcript L (pairNext P i j) (remain (pairNext P i j) (pairGain P i j) S) v q) :
    Transcript L P S v (.plane (P i) (P j)::q) := by
  have z := (hr.2 i j).resolve_left (cross_sym P _ _ e)
  have c := fun l => both_sides z (hr.2 l i) (hr.2 l j)
  refine ⟨Nat.succ_le_of_lt (lt_of_le_of_lt p.short (card_lt_card (pair_smaller hr hi e))),
    Legal.plane (hw i hi) (hw j hj) (hr.1 i) (hr.1 j) z
      (p.keeps (P i) (fun l _ => (c l).1)) (p.keeps (P j) (fun l _ => (c l).2)) p.legal,
    fits_add.mpr ⟨h,p.fits⟩,?_,?_⟩
  · intro N t
    exact respects_add.mpr ⟨⟨t i hi,t j hj⟩,p.keeps N
      (fun l hl => unaffected (t i hi) (t j hj) (t l (membership.mp hl).1))⟩
  · intro y hy hh l hl
    obtain ⟨hy0,hy1⟩ := fits_add.mp hh
    exact match_rows hv hy p hy1 l hl (gain_bounds _ _ _).1
      (word_scale (hr.1 i) (hr.1 j) (hr.1 l) (hr.2 l i) (hr.2 l j) h)
      (word_scale (hr.1 i) (hr.1 j) (hr.1 l) (hr.2 l i) (hr.2 l j) hy0)

theorem induced_pin (hr : related P) (hv : ‖v‖=1) (cat : Catalog L)
    {i : ι} (hi : i∈S) (li : L (P i)) (ne : (around P S i).Nonempty)
    (align : Aligned (P i) v) (p : Transcript L P (remain P (axisGain P i) S) v q) :
    ∃ b : Slot E, Transcript L P S v (b::q) := by
  classical
  obtain ⟨N,hN,hl,hn,h0⟩ := sign_for align (hr.1 i) L cat li
  refine ⟨.pin N,grow_pin hi hN hn hl h0 (axis_smaller ne) p
    (fun j hj => (keep_def.mp (axis_included _ _ _ hj)).2) ?_⟩
  intro y hy he j hj ht
  by_cases f : P j=1
  · rw [f,ev_one hv,ev_one hy]
  have u : cross P i j := by
    by_contra c
    exact ht (membership.mpr ⟨hj,by rw [axisGain,ite_eq_right c];norm_num,f⟩)
  have e := anti_sign hN ((hr.2 j i).resolve_left u)
  rw [annihilated hn e (Or.inl he),annihilated hn e (Or.inl h0)]

#print axioms catalog_step
#print axioms comm_prod
#print axioms unaffected
#print axioms grow_plane
#print axioms induced_pin
end PauliPrices

namespace PauliPrices
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}
variable {L : Op E → Prop} {q : List (Slot E)} {T : Finset ι}

theorem short_proof (t : Readable P S v) (hr : related P) (hv : ‖v‖=1)
    (cat : Catalog L) (hw : ∀ i∈S,L (P i)) :
    ∃ q : List (Slot E), Transcript L P S v q := by
  induction t with
  | terminal h a => exact commuting_record cat hr hv hw h a
  | @single P S y i hi h a _ ih =>
    obtain ⟨q,p⟩ := ih hr hv (fun k hk => hw k (membership.mp hk).1)
    obtain ⟨b,g⟩ := induced_pin hr hv cat hi (hw i hi) h a p
    exact ⟨b::q,g⟩
  | @double P S y i j hi hj h a _ ih =>
    obtain ⟨q,p⟩ := ih (next_signs hr i j) hv
      (fun k hk => catalog_step cat (hw i hi) (hw j hj) (hw k (membership.mp hk).1))
    exact ⟨.plane (P i) (P j)::q,grow_plane hr hv hw hi hj h a p⟩

theorem same_energy (t : Transcript L P S v q) (w : ι → ℝ)
    {y : E} (hy : ‖y‖=1) (h : Fits q y) : energy P w S y=energy P w S v := by
  have e : ev (weighted P w S) y = ev (weighted P w S) v := by
    rw [weight_ev,weight_ev]
    exact sum_congr rfl (fun i hi => by rw [t.determines y hy h i hi])
  rw [energy,energy,e]

/-- The resulting list consists of compatible signed axes and independent
anticommuting pairs. It is satisfiable and fixes all of the original means.
This is the mathematical certificate. Encoding letters and performing the
binary elimination for ordinary Pauli words are separate finite algorithms. -/
theorem short_certificate [FiniteDimensional ℝ E] (hr : related P)
    (cat : Catalog L) (hi : ∀ i∈S,L (P i)) (hw : ∀ i, 0<w i)
    (v : E) (hv : ‖v‖=1) :
    ∃ q : List (Slot E), q.length≤S.card ∧ Legal L q ∧ (∃ y, ‖y‖=1 ∧ Fits q y) ∧
      (∀ x, ‖x‖=1 → Fits q x →
        (∀ i∈S, Digit S.card (ev (P i) x)) ∧
        energy P w S x≤(327/200)*energy P w S v) ∧
      ∀ x y, ‖x‖=1 → ‖y‖=1 → Fits q x → Fits q y → ∀ i∈S,ev (P i) x=ev (P i) y := by
  obtain ⟨u,hu,hc,h⟩ := universal_certificate hr hw S v hv
  obtain ⟨a,m⟩ := short_proof hc hr hu cat hi
  refine ⟨a,m.short,m.legal,⟨u,hu,m.fits⟩,?_,?_⟩
  · intro x hx f
    constructor
    · intro i i0
      rw [m.determines x hx f i i0]
      exact exact_values hc hr hu i i0
    · rw [same_energy m w hx f]
      exact h
  · intro x y hx hy a0 b0 i hi0
    rw [m.determines x hx a0 i hi0,m.determines y hy b0 i hi0]

theorem finite_threshold [FiniteDimensional ℝ E] (hr : related P)
    (cat : Catalog L) (hi : ∀ i∈S,L (P i)) (hw : ∀ i, 0<w i)
    (v : E) (hv : ‖v‖=1) (h : energy P w S v≤27/100) :
    ∃ q : List (Slot E), q.length≤S.card ∧ Legal L q ∧ (∃ y, ‖y‖=1 ∧ Fits q y) ∧
       ∀ x, ‖x‖=1 → Fits q x → energy P w S x + 171/20000 ≤ 9/20 := by
  obtain ⟨q,n,l,g,t,_⟩ := short_certificate hr cat hi hw v hv
  refine ⟨q,n,l,g,?_⟩
  intro x hx e
  linarith [(t x hx e).2]

#print axioms short_proof
#print axioms same_energy
#print axioms short_certificate
#print axioms finite_threshold
end PauliPrices

namespace PauliPrices
open Finset

noncomputable def baseline : ℝ := 258/1000 + (72/1000)*((1-magic)/2)

theorem baseline_bounds : 26854/100000≤baseline ∧ baseline≤26855/100000 := by
  have h : magic≤7072/10000 := by nlinarith [magic_sq]
  unfold baseline
  constructor <;> linarith [magic_lo]

theorem full_bill : (386:ℝ)/1000+72/1000+25/1000+516/1000+1/1000=1 := by norm_num

theorem offset_correction {n p : ℝ} (hn : 4096≤n) (hp : p≤902/1000) :
    p/(2*(n-1)) ≤ 111/1000000 := by
  rw [div_le_iff₀ (by linarith : 0<2*(n-1))]
  linarith

theorem yes_padding {v c : ℝ} (h : v≤1/1000) (hc : c≤1/1000) :
    baseline + 386/1000*v + c < 27/100 := by
  linarith [baseline_bounds.2]

theorem no_padding {v e : ℝ} (h : 49/100≤v) (he : e≤111/1000000) :
    9/20 < baseline + 386/1000*v - e := by
  linarith [baseline_bounds.1]

theorem stabilizer_excluded {e : ℝ} (he : e≤111/1000000) :
    27/100 < 258/1000 + 72/1000*(1/4)-e := by linarith

theorem defect_bound {e d : ℝ} (he : e≤111/1000000)
    (h : baseline+25/1000*d-e≤27/100) : d<63/1000 := by
  linarith [baseline_bounds.1]

theorem markov_mass {d good : ℝ} (hd : d<63/1000)
    (h : (1-good)*(2/25) ≤ d) : 17/80 < good := by linarith

theorem dimension_floor {D T R : ℝ} (hd : 0<D) (ht : 0<T)
    (h : 17/80 < T*(R/D)) : 17/80*(D/T) < R := by
  rw [←mul_div_assoc,lt_div_iff₀ hd] at h
  rw [←mul_div_assoc,div_lt_iff₀ ht]
  linarith

theorem integer_tail :
    (25:ℕ)^200 < 2^81 * 2^16 * 23^184 := by norm_num

theorem margin_old {k : ℝ} (hk : 1669/1000 ≤ k) :
    9/20 < k*(27/100) := by linarith

#print axioms baseline_bounds
#print axioms full_bill
#print axioms offset_correction
#print axioms yes_padding
#print axioms no_padding
#print axioms stabilizer_excluded
#print axioms defect_bound
#print axioms markov_mass
#print axioms dimension_floor
#print axioms integer_tail
#print axioms margin_old
end PauliPrices

namespace PauliPrices
open Finset

noncomputable def pinCost : ℝ := 1/3 - 1/1000
noncomputable def localCost : ℝ := (1-magic)/3

theorem clause_bill : pinCost+4*(1/6)+1/1000=1 := by norm_num [pinCost]

theorem costly_pin : magic/3 ≤ pinCost := by
  have h : magic ≤ 71/100 := by nlinarith [magic_sq]
  unfold pinCost;linarith

theorem block_formula (x : ℝ) :
    (1-x)*localCost+x*(1/3) = localCost + magic*x/3 := by
  unfold localCost;ring

theorem matching_sector {x z : ℝ} (h : x^2+z^2≤1) :
    localCost≤1/3-(x+z)/6 := by
  have t : x+z ≤ 2*magic := by
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by linarith [magic_pos])).mp
    rw [sq_abs]
    linarith [sq_nonneg (x-z),magic_sq]
  unfold localCost
  linarith

theorem exact_sector : magic^2+magic^2=1 ∧
    1/3-(magic+magic)/6=localCost := by
  unfold localCost
  exact ⟨by linarith [magic_sq],by ring⟩

theorem opposite_sector :
    1/3≤pinCost+localCost ∧ localCost≤pinCost+1/3 := by
  unfold localCost
  have t := costly_pin
  constructor <;> linarith [magic_pos]

theorem honest_energy {f a : ℝ} (hf : f≤1/1000) (ha : a≤1/1000) :
    localCost+magic*f/3+a<1/10 := by
  unfold localCost
  linarith [mul_le_mul_of_nonneg_left hf magic_pos.le,magic_lo]

theorem false_energy {f : ℝ} (hf : 49/100≤f) :
    33/200 < localCost+magic*f/3 := by
  have h : magic≤71/100 := by nlinarith [magic_sq]
  unfold localCost
  linarith [mul_le_mul_of_nonneg_left hf magic_pos.le]

theorem strong_price_gap {e s : ℝ} (he : e≤1/10)
    (hs : s≤(327/200)*e) : s≤327/2000 ∧ s+3/2000≤33/200 := by constructor <;> linarith

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {ι : Type*}
variable {P : ι → Op E} {S : Finset ι} {A B N : Op E} {v : E}
variable {D : Submodule ℝ E} {w : ι → ℝ}
variable {R : ι → Op E} {g : ι → ℝ} {r : ℝ}
variable {L : Op E → Prop} {q : List (Slot E)} {T : Finset ι}

theorem hard_threshold [FiniteDimensional ℝ E] (hr : related P)
    (cat : Catalog L) (hi : ∀ i∈S,L (P i)) (hw : ∀ i, 0<w i)
    (v : E) (hv : ‖v‖=1) (h : energy P w S v≤1/10) :
    ∃ t : List (Slot E), t.length≤S.card ∧ Legal L t ∧ (∃ y, ‖y‖=1 ∧ Fits t y) ∧
       ∀ x, ‖x‖=1 → Fits t x → energy P w S x + 3/2000 ≤ 33/200 := by
  obtain ⟨a,n,l,b,p,_⟩ := short_certificate hr cat hi hw v hv
  exact ⟨a,n,l,b,fun x hx e => (strong_price_gap h (p x hx e).2).2⟩

#print axioms clause_bill
#print axioms costly_pin
#print axioms block_formula
#print axioms matching_sector
#print axioms exact_sector
#print axioms opposite_sector
#print axioms honest_energy
#print axioms false_energy
#print axioms strong_price_gap
#print axioms hard_threshold
end PauliPrices

namespace PauliPrices
open Finset

theorem signed_product {x y c s : ℝ} (lo : 0≤c) (hs : |s|≤c) :
    s*x*y ≤ c*(x^2+y^2)/2 := by
  have p : 2*|x*y|≤x^2+y^2 := by
    rw [abs_mul]
    linarith [sq_nonneg (|x|-|y|),sq_abs x,sq_abs y]
  have t := le_abs_self (s*x*y)
  rw [mul_assoc,abs_mul] at t
  rw [mul_assoc]
  linarith [mul_le_mul_of_nonneg_right hs (abs_nonneg (x*y)),mul_le_mul_of_nonneg_left p lo]

theorem product_price {a b c u v x y z l r : ℝ}
    (h1 : u^2+v^2+x^2≤1) (h2 : y^2+z^2+l^2≤1)
    (h : |a|≤pinCost) (hb : |b|≤1/6) (hc : |c|≤1/6)
    (he : r= (pinCost + 4*(1/6) - (a*x*l+b*u*y+c*v*z+b*x-c*l))/2) :
    1/6 ≤ r := by
  have bound : (1:ℝ)/6≤pinCost := by norm_num [pinCost]
  have cost : 0≤pinCost := by linarith
  have hz := signed_product cost h (x:=x) (y:=l)
  have hu := signed_product cost (hb.trans bound) (x:=u) (y:=y)
  have hv := signed_product cost (hc.trans bound) (x:=v) (y:=z)
  have xx : |x|≤1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    linarith [sq_nonneg u,sq_nonneg v]
  have ll : |l|≤1 := by
    apply (sq_le_sq₀ (abs_nonneg _) zero_le_one).mp
    rw [sq_abs]
    linarith [sq_nonneg y,sq_nonneg z]
  have ex : |b*x|≤1/6 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) xx).trans hb
  have el : |c*l|≤1/6 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) ll).trans hc
  linarith [mul_le_mul_of_nonneg_left h1 cost,mul_le_mul_of_nonneg_left h2 cost,
    le_abs_self (b*x),neg_le_abs (c*l)]

theorem log_qubit_budget {a b c d : ℝ} (h1 : a^2+b^2≤1) (h2 : c^2+d^2≤1) :
    a+b+c+d ≤ 4*magic := by
  have x := matching_sector h1
  have y := matching_sector h2
  unfold localCost at x y
  linarith

theorem active_block_mean (f : ℝ) :
    (1-f)*(1/6)+f*localCost=(1-(Real.sqrt 2-1)*f)/6 := by
  unfold localCost magic
  ring

theorem active_fraction {f e : ℝ} (hf : 0≤f)
    (h : (1-(Real.sqrt 2-1)*f)/6≤e) :
    (e≤33/200 → 3/125<f) ∧ (e≤1/10 → 24/25<f) := by
  have p : Real.sqrt 2-1<83/200 := by nlinarith [sqrt_two]
  have t := mul_le_mul_of_nonneg_right p.le hf
  constructor <;> intro he <;> linarith

#print axioms signed_product
#print axioms product_price
#print axioms log_qubit_budget
#print axioms active_block_mean
#print axioms active_fraction
end PauliPrices

namespace PauliPrices
open Finset

/-- Cleared rational comparisons used after the tensor-product estimate. -/
theorem yes_root :
    ((1:ℝ)/2)^1 > ((1-(1/2)/6)*(1017/1000))^10 := by norm_num

theorem threshold_root :
    ((99:ℝ)/100)^33 > ((1-(1/100)/6)*(1000009/1000000))^200 := by norm_num

theorem same_power {a b : ℝ} {p : ℕ} (hb : 0≤b) (h : a^p < b^p) : a<b := by
  by_contra! e
  exact h.not_ge (pow_le_pow_left₀ hb e p)

theorem one_bell {r c p : ℝ} (hr : 0<r)
    (h : c < r*p) : c/r < p := by
  rw [div_lt_iff₀ hr]
  linarith

theorem rank_rule {a b q R : ℝ} {m p : ℕ} (h : (a*b)^p<q)
    (ha : 0<a) (hb : 0<b) (hr : 0<R) (hm : 0<m)
    (hold : q^m≤(R*(a^m))^p) : b^m<R := by
  have h1 := pow_lt_pow_left₀ h (show 0≤(a*b)^p by positivity) (ne_of_gt hm)
  rw [←pow_mul,mul_comm p m,pow_mul,mul_pow] at h1
  have t := same_power (by positivity) (h1.trans_le hold)
  exact lt_of_mul_lt_mul_left (by simpa [mul_comm R] using t) (by positivity : 0≤a^m)

#print axioms yes_root
#print axioms threshold_root
#print axioms same_power
#print axioms one_bell
#print axioms rank_rule
end PauliPrices

namespace PauliPrices
open Finset

open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def walkRate : ℝ := 1/512
noncomputable def portRate : ℝ := 7/4096

theorem walk_slack : walkRate^2+portRate+portRate^2 < walkRate := by
  norm_num [walkRate,portRate]

theorem two_parts {a b c : ℝ} (_hb : 0≤b) (hc : 0≤c) (ht : c≤portRate*b) :
    walkRate^2*a^2+2*|a| *c+c^2≤walkRate*(a^2+b^2) := by
  have h₁ := mul_le_mul_of_nonneg_left ht (abs_nonneg a)
  have h₂ := (sq_le_sq₀ hc (hc.trans ht)).mpr ht
  have h₃ := sq_nonneg (|a|-b)
  rw [sub_sq,sq_abs] at h₃
  unfold portRate walkRate at *
  linarith [sq_nonneg a,sq_nonneg b]

theorem absolute_move {a b : E} {R : Op E} (r : Reflection R) :
    |⟪a,R b⟫_ℝ|≤‖a‖*‖b‖ := by
  simpa only [reflection_unit r] using abs_real_inner_le_norm a (R b)

theorem walk_operator {u v : E} {A R : Op E} (r : Reflection R)
    (ha : symmetric A) (hu : A u=u) (hv : ‖A v‖≤portRate*‖v‖)
    (hr : |ev R u|≤walkRate^2*‖u‖^2) (ho : ⟪u,v⟫_ℝ=0) :
    |ev (A*R*A) (u+v)| ≤ walkRate*‖u+v‖^2 := by
  have p : ev (A*R*A) (u+v)=ev R u+2*⟪u,R (A v)⟫_ℝ+ev R (A v) := by
    change ⟪u+v,A (R (A (u+v)))⟫_ℝ=_
    rw [ha,map_add,hu]
    simpa only [ev,one_smul,one_pow,mul_one,one_mul] using ev_add R r.sym u (A v) 1
  rw [p,norm_add_sq_real,ho,mul_zero,add_zero]
  have a := absolute_move (a:=u) (b:=A v) r
  have b : |ev R (A v)| ≤ ‖A v‖^2 := by
    rw [sq]; exact absolute_move r
  have e := abs_add_le (ev R u+2*⟪u,R (A v)⟫_ℝ) (ev R (A v))
  have t := abs_add_le (ev R u) (2*⟪u,R (A v)⟫_ℝ)
  rw [abs_mul,abs_of_pos (show (0:ℝ)<2 by norm_num)] at t
  have h := two_parts (a:=‖u‖) (norm_nonneg v) (norm_nonneg _) hv
  rw [abs_of_nonneg (norm_nonneg _)] at h
  linarith

#print axioms walk_slack
#print axioms two_parts
#print axioms absolute_move
#print axioms walk_operator
end PauliPrices

namespace PauliPrices
open Finset

variable {ι : Type*} {S : Finset ι}

theorem slot_square (x : ℝ) :
    3*walkRate*|x| ≤ x^2+(3*walkRate/2)^2 := by
  have a := sq_nonneg (|x|-3*walkRate/2)
  rw [sub_sq,sq_abs] at a
  linarith

theorem slot_error (a t : ι → ℝ) (h1 : ∀ i∈S, 1≤t i) (h2 : ∀ i∈S, t i≤2)
    (he : ∑ i∈S, (a i)^2 ≤ S.card*walkRate^2) :
    ∑ i∈S, t i * |a i| ≤ (3*walkRate/2)*∑ i∈S, t i := by
  have h : ∑ i∈S, (1:ℝ)≤ ∑ i∈S, t i := sum_le_sum h1
  simp only [sum_const,nsmul_eq_mul,mul_one] at h
  have hp : ∀ i∈S, 3*walkRate*(t i * |a i|) ≤
      2*(a i)^2+(3*walkRate/2)^2*t i := by
    intro i hi
    linarith [mul_le_mul_of_nonneg_left (slot_square (a i)) (show 0≤t i by linarith [h1 i hi]),
      mul_le_mul_of_nonneg_right (h2 i hi) (sq_nonneg (a i))]
  have e := sum_le_sum hp
  rw [sum_add_distrib,←mul_sum,←mul_sum,←mul_sum] at e
  unfold walkRate at *
  linarith

theorem prod_unit {x y z : ℝ} (hx : |x|≤1) (hy : |y|≤1) :
    |z*x*y| ≤ |z| := by
  rw [abs_mul,abs_mul]
  exact (mul_le_of_le_one_right (by positivity) hy).trans (mul_le_of_le_one_right (abs_nonneg _) hx)

theorem three_changes {a b c p q r : ℝ}
    (hp : |p|≤1) (hq : |q|≤1) (hb : |b|≤1) (hc : |c|≤1) :
    |a*b*c-p*q*r|≤|a-p|+|b-q|+|c-r| := by
  have e : a*b*c-p*q*r=(a-p)*b*c+(b-q)*p*c+(c-r)*p*q := by ring
  rw [e]
  apply (abs_add_le _ _).trans
  exact add_le_add ((abs_add_le _ _).trans
    (add_le_add (prod_unit hb hc) (prod_unit hp hc))) (prod_unit hp hq)

theorem fractional_soundness {p q : ℝ} (h : |q|≤1/100)
    (ht : |p-q| ≤ 3*(3*walkRate/2)) :
    49/100 < (1-p)/2 := by
  unfold walkRate at ht
  linarith [le_abs_self q, le_abs_self (p-q)]

theorem variable_occurrences {r n : ℕ} (hs : r≤2*n)
    (hn : n≤r) (w : ℝ) (hw : 0≤w) :
    (r:ℝ)*w^2≤2*(n:ℝ)*w^2 ∧ (n:ℝ)*w≤(r:ℝ)*w := by
  have h : (r:ℝ)≤2*n := by exact_mod_cast hs
  have g : (n:ℝ)≤r := by exact_mod_cast hn
  exact ⟨mul_le_mul_of_nonneg_right h (sq_nonneg _),mul_le_mul_of_nonneg_right g hw⟩

#print axioms slot_square
#print axioms slot_error
#print axioms prod_unit
#print axioms three_changes
#print axioms fractional_soundness
#print axioms variable_occurrences
end PauliPrices

namespace PauliPrices
open Finset

variable {ι κ ν : Type*}

theorem independent_triples (X : Finset ι) (Y : Finset κ) (Z : Finset ν)
    (p : ι → ℝ) (q : κ → ℝ) (r : ν → ℝ) :
    (∑ i∈X, ∑ j∈Y, ∑ k∈Z, p i*q j*r k) =
    (∑ i∈X, p i)*(∑ j∈Y, q j)*(∑ k∈Z, r k) := by
  simp only [←mul_sum,←sum_mul]

theorem marginal_two (a b : ℝ) :
    (a/500+b/500)/2=(a+b)/1000 := by ring

theorem marginal_cycle {T : Finset ι} (h : T.card=1000) (x : ι → ℝ)
    (f g : ι → ι) (ha : ∑ i∈T,x (f i) = ∑ i∈T,x i)
    (hb : ∑ i∈T,x (g i) = ∑ i∈T,x i) :
    (∑ i∈T, ((∑ j∈T,x j)-x i-x (f i)-x (g i))/997)/1000 =
    (∑ i∈T,x i)/1000 := by
  simp only [←sum_div,sum_sub_distrib,sum_const,nsmul_eq_mul,h,ha,hb]
  norm_num
  ring

theorem normalized_list (r a b c d : ℝ) :
    (997*r+500*a+500*b+500*c+500*d)/3000 =
    pinCost*r+(a+b+c+d)/6 := by unfold pinCost;ring

theorem block_count {M n : ℕ} (h : 0<n) (hs : 3*n≤M) :
    1≤M+1-3*n ∧ M+1-3*n≤M ∧
    2997*M+(3*n+2*M-1)+(M+1-3*n)=3000*M := by omega

theorem max_degree : 8000*(2^48:ℕ)^3+4<2^157 ∧
    997+3*500+1+2≤(2500:ℕ) := by norm_num

theorem controlled_bill {m n : ℕ} (hm : 0<m) (hn : n≤3*m) :
    3*(1000*n)≤4000*(m*(2^48)^3) ∧ 0<4000*(m*(2^48)^3) := by
  norm_num
  omega

#print axioms independent_triples
#print axioms marginal_two
#print axioms marginal_cycle
#print axioms normalized_list
#print axioms block_count
#print axioms max_degree
#print axioms controlled_bill
end PauliPrices

