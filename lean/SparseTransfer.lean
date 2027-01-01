import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Fourier.ZMod
import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.GroupTheory.Perm.Basic
import Mathlib.GroupTheory.Perm.Support
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Abel

namespace QubitExchange

open Finset Matrix

abbrev Bits (n : ℕ) := Fin n → Fin 2
abbrev State (n : ℕ) := Bits n → ℝ
abbrev Wave (n : ℕ) := Bits n → ℂ

noncomputable def energy {α : Type} [Fintype α] (H : Matrix α α ℂ) (w : α → ℂ) :=
   (star w ⬝ᵥ H *ᵥ w).re

noncomputable def sq {α : Type} [Fintype α] (v : α → ℝ) := v ⬝ᵥ v

end QubitExchange


namespace QubitExchange
open Finset

open Matrix

variable {n : ℕ}

noncomputable def line (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j =>
    if i=j then (if i.val=0 then 0 else 1/2) + (if i.val+1=n then 0 else 1/2)
    else if i.val+1=j.val ∨ j.val+1=i.val then -1/2 else 0

noncomputable def atLeft (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i.val=0 then 1 else 0)
noncomputable def atRight (n : ℕ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.diagonal (fun i => if i.val+1=n then 1 else 0)

noncomputable def step (i j : Fin n) : ℝ := if i.val+1=j.val then 1 else 0

theorem line_symm (n : ℕ) : (line n)ᵀ=line n := by
  ext i j
  by_cases he : i=j
  · subst j
    rfl
  · simp [line,he,Ne.symm he,or_comm]

theorem line_entry (i j : Fin n) :
    line n i j =
      (if i=j then (if i.val=0 then (0:ℝ) else 1/2) + (if i.val+1=n then 0 else 1/2)
       else 0) - (step i j + step j i)/2 := by
  simp only [line,Matrix.of_apply,step]
  by_cases h : i=j
  · subst j
    simp
  · simp only [h,ite_false]
    split_ifs <;> first | omega | norm_num

theorem next_term (i : Fin n) (f : Fin n → ℝ) :
    (∑ j,step i j * f j) =
      if h : i.val+1=n then 0 else f ⟨i.val+1,by omega⟩ := by
  split
  · rename_i hi
    exact sum_eq_zero fun j _ => by
      have h : i.val+1≠j.val := by omega
      simp [step,h]
  · rename_i hi
    let b : Fin n := ⟨i.val+1,by omega⟩
    have h (j : Fin n) : step i j * f j = if b=j then f j else 0 := by
      simp [step,b,Fin.ext_iff]
    simp_rw [h]
    exact Fintype.sum_ite_eq _ _

theorem prev_term (i : Fin n) (f : Fin n → ℝ) :
    (∑ j,step j i * f j) =
      if h : i.val=0 then 0 else f ⟨i.val-1,by omega⟩ := by
  split
  · rename_i hi
    exact sum_eq_zero fun j _ => by
      have h : j.val+1≠i.val := by omega
      simp [step,h]
  · rename_i hi
    let b : Fin n := ⟨i.val-1,by omega⟩
    have h (j : Fin n) : step j i * f j = if b=j then f j else 0 := by
      have h' : j.val+1=i.val ↔ b=j := by
        rw [Fin.ext_iff]
        dsimp [b]
        omega
      simp [step,h']
    simp_rw [h]
    exact Fintype.sum_ite_eq _ _

theorem line_action (i : Fin n) (f : Fin n → ℝ) :
    (line n *ᵥ f) i = ((if i.val=0 then 0 else 1/2) + (if i.val+1=n then 0 else 1/2))*f i -
      ((∑ j,step i j * f j)+(∑ j,step j i * f j))/2 := by
  change (∑ j,line n i j*f j)=_
  simp only [line_entry,sub_mul,div_mul_eq_mul_div,add_mul,ite_mul,zero_mul,
    sum_sub_distrib,sum_add_distrib,←sum_div]
  simp

#print axioms line_symm
#print axioms line_entry
#print axioms next_term
#print axioms prev_term
#print axioms line_action
end QubitExchange

namespace QubitExchange
open Finset

open Matrix

variable {n : ℕ}

theorem degree_count (i : Fin n) :
    (∑ j,step i j) + (∑ j,step j i) =
    2*((if i.val=0 then 0 else 1/2) + (if i.val+1=n then 0 else 1/2)) := by
  have h := next_term i (fun _ => 1)
  have g := prev_term i (fun _ => 1)
  simp only [mul_one] at h g
  rw [h,g]
  split_ifs <;> norm_num

theorem difference_action (i : Fin n) (f : Fin n → ℝ) :
    (line n *ᵥ f) i = ((∑ j,step i j*(f i-f j))+(∑ j,step j i*(f i-f j)))/2 := by
  simp only [line_action,mul_sub,sum_sub_distrib,←sum_mul]
  linarith only [congrArg (fun t : ℝ => t*f i) (degree_count i)]

theorem line_form (f : Fin n → ℝ) :
    f ⬝ᵥ line n *ᵥ f = (∑ i,∑ j,step i j*(f i-f j)^2)/2 := by
  change ∑ i,f i*(line n *ᵥ f) i = _
  simp only [difference_action,←mul_div_assoc,mul_add,mul_sum,←sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => f i*(step j i*(f i-f j))),←sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro j _
  ring

noncomputable def ends (n : ℕ) (a b : ℝ) :=
    line n + a • atLeft n + b • atRight n

theorem ghost (f : ℝ → ℝ) (a b : ℝ)
    (hl : f (-1) = (1-2*a)*f 0) (hr : f n = (1-2*b)*f ((n:ℝ)-1))
    (i : Fin n) :
    (ends n a b *ᵥ (fun j => f j.val)) i =
      f i.val - (f ((i.val:ℝ)-1) + f ((i.val:ℝ)+1))/2 := by
  simp only [ends,add_mulVec,smul_mulVec,atLeft,atRight,Pi.add_apply,Pi.smul_apply,
    smul_eq_mul,mulVec_diagonal,line_action,next_term,prev_term]
  by_cases h : i.val=0
  · by_cases h' : i.val+1=n
    · have ht : (n:ℝ)=1 := by exact_mod_cast (show n=1 by omega)
      rw [ht] at hr
      simp only [sub_self] at hr
      simp [show 1=n by omega,h,hl,hr]
      ring
    · simp [h,show 1≠n by omega,hl]
      ring
  · have hp : ((i.val-1:ℕ):ℝ)=(i.val:ℝ)-1 := by
      rw [Nat.cast_sub (by omega),Nat.cast_one]
    by_cases h' : i.val+1=n
    · have ht : (n:ℝ)=(i.val:ℝ)+1 := by exact_mod_cast h'.symm
      rw [ht,add_sub_cancel_right] at hr
      simp [h,h',hp,hr]
      ring
    · simp [h,h',hp]
      ring

#print axioms degree_count
#print axioms difference_action
#print axioms line_form
#print axioms ghost
end QubitExchange

namespace QubitExchange
open Finset

open Matrix

noncomputable def cosine (n : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun j => Real.cos (((j.val:ℝ)+1/2)*t)
noncomputable def sine (n : ℕ) (t : ℝ) : Fin n → ℝ :=
  fun j => Real.sin (((j.val:ℝ)+1/2)*t)
noncomputable def level (t : ℝ) := 1-Real.cos t

theorem cos_axis (x t : ℝ) :
    Real.cos ((x+1/2)*t) -
      (Real.cos ((x-1+1/2)*t)+Real.cos ((x+1+1/2)*t))/2 =
      level t * Real.cos ((x+1/2)*t) := by
  rw [show (x-1+1/2)*t=(x+1/2)*t-t by ring,show (x+1+1/2)*t=(x+1/2)*t+t by ring,
      Real.cos_add ((x+1/2)*t) t,Real.cos_sub ((x+1/2)*t) t,level]
  ring

theorem sin_axis (x t : ℝ) :
    Real.sin ((x+1/2)*t) -
      (Real.sin ((x-1+1/2)*t)+Real.sin ((x+1+1/2)*t))/2 =
      level t * Real.sin ((x+1/2)*t) := by
  rw [show (x-1+1/2)*t=(x+1/2)*t-t by ring,show (x+1+1/2)*t=(x+1/2)*t+t by ring,
      Real.sin_add ((x+1/2)*t) t,Real.sin_sub ((x+1/2)*t) t,level]
  ring

theorem cos_right (n t : ℝ) (hc : Real.sin (n*t)=0) :
    Real.cos ((n+1/2)*t)=(1-2*0)*Real.cos ((n-1+1/2)*t) := by
  rw [show (n+1/2)*t=n*t+t/2 by ring,show (n-1+1/2)*t=n*t-t/2 by ring,
    Real.cos_add,Real.cos_sub,hc]
  ring

theorem sin_right (n t b : ℝ)
    (hc : (b=0 ∧ Real.cos (n*t)=0) ∨ (b=1 ∧ Real.sin (n*t)=0)) :
    Real.sin ((n+1/2)*t)=(1-2*b)*Real.sin ((n-1+1/2)*t) := by
  rw [show (n+1/2)*t=n*t+t/2 by ring,show (n-1+1/2)*t=n*t-t/2 by ring,
    Real.sin_add,Real.sin_sub]
  rcases hc with ⟨rfl,h⟩|⟨rfl,h⟩ <;> rw [h] <;> ring

theorem cos_mode (n : ℕ) (t : ℝ) (hc : Real.sin (n*t)=0) :
    line n *ᵥ cosine n t = level t • cosine n t := by
  funext i
  have h := ghost (n:=n) (fun r => Real.cos ((r+1/2)*t)) 0 0 (by
    rw [show ((-1:ℝ)+1/2)*t = -((0+1/2)*t) by ring,Real.cos_neg]
    ring) (cos_right n t hc) i
  unfold cosine
  simpa only [ends,zero_smul,add_zero,cos_axis,Pi.smul_apply,smul_eq_mul] using h

theorem sin_mode (n : ℕ) (t b : ℝ)
    (hc : (b=0 ∧ Real.cos (n*t)=0) ∨ (b=1 ∧ Real.sin (n*t)=0)) :
    ends n 1 b *ᵥ sine n t = level t • sine n t := by
  funext i
  have h := ghost (n:=n) (fun r => Real.sin ((r+1/2)*t)) 1 b (by
    rw [show ((-1:ℝ)+1/2)*t = -((0+1/2)*t) by ring,Real.sin_neg]
    ring) (sin_right n t b hc) i
  unfold sine
  simpa only [sin_axis,Pi.smul_apply,smul_eq_mul] using h

theorem first_cos (n : ℕ) (hn : 1≤n) (t : ℝ) (h0 : 0≤t) (ht : t<Real.pi) :
    cosine n t ≠ 0 := by
  intro hc
  have h := congrFun hc (⟨0,hn⟩ : Fin n)
  have hp := Real.cos_pos_of_mem_Ioo (x:=((0:ℝ)+1/2)*t)
    ⟨by linarith [Real.pi_pos],by linarith⟩
  apply hp.ne'
  simpa only [cosine,Nat.cast_zero,Pi.zero_apply] using h

theorem first_sin (n : ℕ) (hn : 1≤n) (t : ℝ) (h0 : 0<t) (ht : t≤Real.pi) :
    sine n t ≠ 0 := by
  intro hc
  have h := congrFun hc (⟨0,hn⟩ : Fin n)
  have hp := Real.sin_pos_of_pos_of_lt_pi (x:=((0:ℝ)+1/2)*t)
    (by linarith) (by linarith [Real.pi_pos])
  apply hp.ne'
  simpa only [sine,Nat.cast_zero,Pi.zero_apply] using h

#print axioms cos_axis
#print axioms sin_axis
#print axioms cos_right
#print axioms sin_right
#print axioms cos_mode
#print axioms sin_mode
#print axioms first_cos
#print axioms first_sin
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
noncomputable def freq (n j : ℕ) := Real.pi*j/n
noncomputable def halfFreq (n j : ℕ) := Real.pi*((j:ℝ)-1/2)/n

variable {n j : ℕ}

theorem integer_node (hn : 1≤n) (j : ℕ) :
    Real.sin (n*freq n j)=0 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : n*freq n j = j*Real.pi := by
    unfold freq
    field_simp
  rw [e,Real.sin_nat_mul_pi]

theorem half_node (hn : 1≤n) (j : ℕ) :
    Real.cos (n*halfFreq n j)=0 := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have e : n*halfFreq n j = j*Real.pi-Real.pi/2 := by
    unfold halfFreq
    field_simp
  rw [e,Real.cos_nat_mul_pi_sub,Real.cos_pi_div_two,mul_zero]

theorem freq_pos (hn : 1≤n) (hj : 1≤j) : 0<freq n j := by
  have h : 0 < (n:ℝ) := by exact_mod_cast hn
  have g : 0 < (j:ℝ) := by exact_mod_cast hj
  unfold freq
  positivity

theorem freq_limit (hj : j<n) : freq n j < Real.pi := by
  have hn : 0<n := by omega
  unfold freq
  rw [div_lt_iff₀ (by positivity)]
  exact mul_lt_mul_of_pos_left (by exact_mod_cast hj) Real.pi_pos

theorem free_modes (hn : 1≤n) (hj : j<n) :
    cosine n (freq n j) ≠ 0 ∧
    line n *ᵥ cosine n (freq n j) = level (freq n j) • cosine n (freq n j) :=
  ⟨first_cos _ hn _ (by unfold freq; positivity) (freq_limit hj),
    cos_mode _ _ (integer_node hn _)⟩

theorem left_modes (hn : 1≤n) (hj : 1≤j) (hu : j≤n) :
    sine n (halfFreq n j) ≠ 0 ∧
    (line n+atLeft n) *ᵥ sine n (halfFreq n j) = level (halfFreq n j) • sine n (halfFreq n j) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have ht : 1 ≤ (j:ℝ) := by exact_mod_cast hj
  have hl : (j:ℝ) ≤ (n:ℝ) := by exact_mod_cast hu
  constructor
  · refine first_sin _ hn _ ?_ ?_
    · unfold halfFreq
      exact div_pos (mul_pos Real.pi_pos (by linarith)) hp
    · unfold halfFreq
      rw [div_le_iff₀ hp]
      exact mul_le_mul_of_nonneg_left (by linarith) Real.pi_pos.le
  · simpa only [ends,one_smul,zero_smul,add_zero] using
      sin_mode n (halfFreq n j) 0 (.inl ⟨rfl,half_node hn j⟩)

theorem both_modes (hn : 1≤n) (hj : 1≤j) (hu : j≤n) :
    sine n (freq n j) ≠ 0 ∧
    (line n+atLeft n+atRight n) *ᵥ sine n (freq n j) =
      level (freq n j) • sine n (freq n j) := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  constructor
  · refine first_sin _ hn _ (freq_pos hn hj) ?_
    unfold freq
    rw [div_le_iff₀ hp]
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast hu) Real.pi_pos.le
  · simpa only [ends,one_smul] using
      sin_mode n (freq n j) 1 (.inr ⟨rfl,integer_node hn j⟩)

#print axioms integer_node
#print axioms half_node
#print axioms freq_pos
#print axioms freq_limit
#print axioms free_modes
#print axioms left_modes
#print axioms both_modes
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}
noncomputable def column (i : Fin n) := cosine n (freq n i.val)
noncomputable def value (i : Fin n) := level (freq n i.val)
noncomputable def gap (n : ℕ) := level (freq n 1)

theorem dot_sq {α : Type} [Fintype α] (f : α → ℝ) :
    sq f = ∑ i, (f i)^2 := by simp [sq,dotProduct,pow_two]

theorem dot_pos {α : Type} [Fintype α] (f : α → ℝ) : 0 ≤ f ⬝ᵥ f := by
  change 0 ≤ sq f
  rw [dot_sq]
  exact sum_nonneg (fun _ _ => sq_nonneg _)

theorem symmetry_dot {α : Type} [Fintype α] (A : Matrix α α ℝ)
    (hs : Aᵀ=A) (x y : α → ℝ) :
    x ⬝ᵥ A *ᵥ y = A *ᵥ x ⬝ᵥ y := by
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hs]

theorem by_index (i : Fin n) :
    column i ≠ 0 ∧ line n *ᵥ column i = value i • column i :=
  free_modes (by have := i.isLt;omega) i.isLt

theorem level_lt (a b : ℕ) (hab : a<b) (hb : b<n) :
    level (freq n a) < level (freq n b) := by
  have hn : 0<n := by omega
  have h : freq n a < freq n b := by
    unfold freq
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_left (by exact_mod_cast hab) Real.pi_pos)
      (by positivity)
  exact sub_lt_sub_left (Real.cos_lt_cos_of_nonneg_of_le_pi (by unfold freq; positivity)
      (freq_limit hb).le h) _

theorem value_inj (n : ℕ) : Function.Injective (value (n:=n)) := by
  apply StrictMono.injective
  intro i j hij
  exact level_lt _ _ hij j.isLt

theorem orthogonal (i j : Fin n) (h : i≠j) : column i ⬝ᵥ column j=0 := by
  have he := symmetry_dot _ (line_symm n) (column i) (column j)
  rw [(by_index i).2,(by_index j).2,dotProduct_smul,smul_dotProduct,
    smul_eq_mul,smul_eq_mul] at he
  exact (mul_eq_zero.mp (show (value i-value j)*(column i ⬝ᵥ column j)=0 by
    linarith only [he])).resolve_left (sub_ne_zero.mpr ((value_inj _).ne h))

theorem all_columns (hn : 1≤n) (f : Fin n → ℝ) :
    ∃ c : Fin n → ℝ, ∑ i,c i • column i=f := by
  let _ : Nonempty (Fin n) := ⟨⟨0,hn⟩⟩
  have h : LinearIndependent ℝ (column (n:=n)) := by
    apply Module.End.eigenvectors_linearIndependent' (line n).mulVecLin value (value_inj n)
    intro i
    rw [Module.End.hasEigenvector_iff,Module.End.mem_eigenspace_iff,Matrix.mulVecLin_apply]
    exact ⟨(by_index i).2,(by_index i).1⟩
  let B := basisOfLinearIndependentOfCardEqFinrank h (Module.finrank_pi ℝ).symm
  refine ⟨fun i => B.repr f i,?_⟩
  have hb := B.sum_repr f
  have he : ⇑B=column := coe_basisOfLinearIndependentOfCardEqFinrank h _
  rw [he] at hb
  exact hb

#print axioms dot_sq
#print axioms dot_pos
#print axioms symmetry_dot
#print axioms by_index
#print axioms level_lt
#print axioms value_inj
#print axioms orthogonal
#print axioms all_columns
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem constant_column (i : Fin n) (hi : i.val=0) :
    column i = fun _ => 1 := by
  ext j
  simp [column,cosine,freq,hi]

theorem constant_value (i : Fin n) (hi : i.val=0) : value i=0 := by
  simp [value,level,freq,hi]

theorem diagonal_form (f c : Fin n → ℝ) (he : ∑ i,c i • column i=f) (i : Fin n) :
    f ⬝ᵥ column i = c i * (column i ⬝ᵥ column i) := by
  rw [dotProduct_comm,←he,dotProduct_sum,sum_eq_single i]
  · rw [dotProduct_smul,smul_eq_mul]
  · intro j _ hj
    rw [dotProduct_smul,orthogonal i j (Ne.symm hj),smul_zero]
  · simp

theorem constant_weight (f c : Fin n → ℝ) (he : ∑ i,c i • column i=f)
    (i : Fin n) (hi : i.val=0) :
    c i*(f ⬝ᵥ column i)=(∑ j,f j)^2/n := by
  have h := diagonal_form f c he i
  rw [constant_column i hi] at h ⊢
  simp [dotProduct] at h ⊢
  have hn : (n:ℝ)≠0 := by
    have : 0<n := by have := i.isLt;omega
    positivity
  rw [eq_div_iff hn]
  linarith only [congrArg (fun (r:ℝ) => r*∑ j,f j) h]

theorem decomposition (hn : 1≤n) (f : Fin n → ℝ) :
    ∃ w : Fin n → ℝ, (∀ i,0≤w i) ∧ (∑ i,w i)=f ⬝ᵥ f ∧
      (∑ i,value i*w i)=f ⬝ᵥ line n *ᵥ f ∧
      ∀ i : Fin n,i.val=0 → w i=(∑ j,f j)^2/n := by
  obtain ⟨c,he⟩ := all_columns hn f
  refine ⟨fun i => c i*(f ⬝ᵥ column i),?_,?_,?_,constant_weight f c he⟩
  · intro i
    change 0 ≤ c i*(f ⬝ᵥ column i)
    rw [diagonal_form f c he i,←mul_assoc,←pow_two]
    exact mul_nonneg (sq_nonneg _) (dot_pos _)
  · calc
      _ = f ⬝ᵥ (∑ i,c i • column i) := by
        simp only [dotProduct_sum,dotProduct_smul,smul_eq_mul]
      _ = _ := by rw [he]
  · calc
      _ = f ⬝ᵥ line n *ᵥ (∑ i,c i • column i) := by
        rw [mulVec_sum,dotProduct_sum]
        apply sum_congr rfl
        intro i _
        rw [mulVec_smul,(by_index i).2,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul]
        ring
      _ = _ := by rw [he]

theorem below_two (i : Fin n) : value i≤2 := by
  unfold value level
  linarith only [Real.neg_one_le_cos (freq n i.val)]

theorem above_gap (i : Fin n) (hi : i.val≠0) : gap n ≤ value i := by
  rcases eq_or_ne i.val 1 with h|h
  · rw [value,h]; exact le_rfl
  · exact (level_lt 1 i.val (by omega) i.isLt).le

#print axioms constant_column
#print axioms constant_value
#print axioms diagonal_form
#print axioms constant_weight
#print axioms decomposition
#print axioms below_two
#print axioms above_gap
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def variance (f : Fin n → ℝ) :=
    f ⬝ᵥ f - (∑ i,f i)^2/n

theorem variance_nonnegative (f : Fin n → ℝ) (hn : 1≤n) : 0≤variance f := by
  obtain ⟨w,hv,hs,_,h0⟩ := decomposition hn f
  let i : Fin n := ⟨0,hn⟩
  unfold variance
  rw [←hs,←h0 i rfl]
  exact sub_nonneg.mpr (single_le_sum (fun j _ => hv j) (mem_univ i))

theorem sharp_line (hn : 1≤n) (f : Fin n → ℝ) :
    gap n * variance f ≤ f ⬝ᵥ line n *ᵥ f ∧ f ⬝ᵥ line n *ᵥ f ≤ 2*(f ⬝ᵥ f) := by
  obtain ⟨w,hv,hs,he,h0⟩ := decomposition hn f
  constructor
  · let u : Fin n := ⟨0,hn⟩
    have hzero : (∑ i : Fin n,if u=i then w i else 0)=w u := Fintype.sum_ite_eq u w
    unfold variance
    rw [←he,←hs,←h0 u rfl,←hzero,←sum_sub_distrib,mul_sum]
    apply sum_le_sum
    intro i _
    by_cases hi : u=i
    · subst i
      rw [constant_value _ rfl]
      simp
    · have h : i.val≠0 := fun hh => hi (Fin.ext hh.symm)
      simpa only [hi,ite_false,sub_zero] using mul_le_mul_of_nonneg_right (above_gap i h) (hv i)
  · rw [←he,←hs,mul_sum]
    exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right (below_two i) (hv i))

theorem gap_lower (hn : 1≤n) : (2:ℝ)/(n:ℝ)^2 ≤ gap n := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  have h1 : (1:ℝ) ≤ n := by exact_mod_cast hn
  let t := Real.pi/(2*n)
  have h : (1:ℝ)/n ≤ Real.sin t := by
    have h2 : t ≤ Real.pi/2 := by
      unfold t
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]
      nlinarith [Real.pi_pos]
    have hi := Real.mul_le_sin (by unfold t; positivity) h2
    have he : 2/Real.pi*t=1/n := by
      unfold t
      have := Real.pi_pos
      field_simp
    rwa [he] at hi
  have e : freq n 1 = 2*t := by
    unfold freq t
    push_cast
    ring
  rw [gap,e,level,Real.cos_two_mul]
  have s := pow_le_pow_left₀ (by positivity) h 2
  rw [div_pow,one_pow] at s
  rw [div_eq_mul_one_div (2:ℝ) ((n:ℝ)^2)]
  linarith only [s,Real.sin_sq_add_cos_sq t]

theorem gap_pos (hn : 1≤n) : 0 < gap n := by
  have hp : (0:ℝ) < n := by exact_mod_cast hn
  exact lt_of_lt_of_le (by positivity) (gap_lower hn)

theorem free_bound (hn : 1≤n) (f : Fin n → ℝ) :
    (1:ℝ)/n^2 * (f ⬝ᵥ f - (∑ i,f i)^2/n) ≤ f ⬝ᵥ line n *ᵥ f ∧
    f ⬝ᵥ line n *ᵥ f ≤ 2*(f ⬝ᵥ f) := by
  refine ⟨le_trans ?_ (sharp_line hn f).1,(sharp_line hn f).2⟩
  exact mul_le_mul_of_nonneg_right
     ((div_le_div_of_nonneg_right (by norm_num) (sq_nonneg (n:ℝ))).trans (gap_lower hn))
     (variance_nonnegative f hn)

#print axioms variance_nonnegative
#print axioms sharp_line
#print axioms gap_lower
#print axioms gap_pos
#print axioms free_bound
end QubitExchange

namespace QubitExchange
open Finset

open Matrix

theorem attains (n : ℕ) (hn : 2≤n) :
    ∃ w : Fin n → ℝ, w≠0 ∧ (∑ i,w i)=0 ∧ line n *ᵥ w = gap n • w ∧
      w ⬝ᵥ line n *ᵥ w = gap n * variance w := by
  let u : Fin n := ⟨0,by omega⟩
  let i : Fin n := ⟨1,by omega⟩
  have hu : u≠i := by simp [u,i]
  have hv := orthogonal u i hu
  rw [constant_column u rfl] at hv
  have he : (∑ j,column i j)=0 := by simpa [dotProduct] using hv
  have h1 : line n *ᵥ column i=gap n • column i := (by_index i).2
  refine ⟨column i,(by_index i).1,he,h1,?_⟩
  rw [h1,dotProduct_smul,smul_eq_mul]
  simp [variance,he]

/-- Three explicit endpoint conventions. The trigonometric parameters use
the index of a wave, while vertices are numbered from zero. -/
theorem path_165 (n : ℕ) (hn : 1≤n) :
    (∀ j : ℕ,j<n →
      let t := Real.pi*j/n
      let v := cosine n t
      v≠0 ∧ line n *ᵥ v=(1-Real.cos t) • v) ∧
    (∀ j : ℕ,1≤j → j≤n →
      let t := Real.pi*((j:ℝ)-1/2)/n
      let v := sine n t
      v≠0 ∧ (line n+atLeft n) *ᵥ v=(1-Real.cos t) • v) ∧
    (∀ j : ℕ,1≤j → j≤n →
      let t := Real.pi*j/n
      let v := sine n t
      v≠0 ∧ (line n+atLeft n+atRight n) *ᵥ v=(1-Real.cos t) • v) ∧
    ∀ v : Fin n → ℝ,
      (1:ℝ)/n^2 * (v ⬝ᵥ v - (∑ i,v i)^2/n) ≤ v ⬝ᵥ line n *ᵥ v ∧
         v ⬝ᵥ line n *ᵥ v ≤ 2*(v ⬝ᵥ v) :=
  ⟨fun _ hj => free_modes hn hj,fun _ h h' => left_modes hn h h',
    fun _ h h' => both_modes hn h h',free_bound hn⟩

#print axioms attains
#print axioms path_165
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

def ones (x : Bits n) : ℕ := ∑ i,(x i).val
def turn (x : Bits n) : Bits n := fun i => 1-x i
def toggle (i : Fin n) (x : Bits n) : Bits n :=
  fun j => if j=i then 1-x j else x j

def togglePerm (i : Fin n) : Equiv.Perm (Bits n) where
  toFun := toggle i
  invFun := toggle i
  left_inv x := by
    ext j
    by_cases hj : j=i <;> simp [toggle,hj]
  right_inv x := by
    ext j
    by_cases hj : j=i <;> simp [toggle,hj]

def reorder (p : Equiv.Perm (Fin n)) : Equiv.Perm (Bits n) :=
  p.symm.arrowCongr (Equiv.refl (Fin 2))

theorem reorder_eq (p : Equiv.Perm (Fin n)) (x : Bits n) : reorder p x=x ∘ p := rfl

theorem bit_cases (u : Fin 2) : u=0 ∨ u=1 := by omega

theorem twice_turn (x : Bits n) : turn (turn x)=x := by
  ext i
  simp [turn]

theorem flip_bit (i : Fin n) (x : Bits n) : toggle i x i=1-x i := by
  simp [toggle]

theorem double_toggle (i : Fin n) (x : Bits n) : toggle i (toggle i x)=x :=
  (togglePerm i).left_inv x

theorem turn_ones (x : Bits n) : ones (turn x) + ones x = n := by
  unfold ones
  rw [←sum_add_distrib]
  have h (i) : (turn x i).val + (x i).val=1 := by
    rcases bit_cases (x i) with hh|hh <;> simp [turn,hh]
  simp only [h,sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one]

theorem toggle_add (i : Fin n) (x : Bits n) (hx : x i=0) :
    ones (toggle i x) = ones x + 1 := by
  have eq (j) : (toggle i x j).val=(x j).val + if i=j then 1 else 0 := by
    by_cases h : i=j
    · subst j; simp [toggle,hx]
    · simp [toggle,h,Ne.symm h]
  unfold ones
  simp only [eq,sum_add_distrib]
  simp

theorem ones_perm (p : Equiv.Perm (Fin n)) (x : Bits n) :
    ones (x ∘ p) = ones x := by
  exact Equiv.sum_comp p (fun i => (x i).val)

theorem toggle_perm (p : Equiv.Perm (Fin n)) (i : Fin n) (x : Bits n) :
    toggle i (x ∘ p) = toggle (p i) x ∘ p := by
  ext j
  simp [toggle]

theorem swap_bits (i j : Fin n) (x : Bits n) (he : x i=x j) :
    x ∘ Equiv.swap i j=x := by
  funext a
  by_cases ha : a=i
  · subst a;simp [he]
  by_cases hb : a=j
  · subst a;simp [he]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb]

theorem swap_unequal (i j : Fin n) (x : Bits n) (he : x i≠x j) :
    x ∘ Equiv.swap i j=toggle j (toggle i x) := by
  have hn : i≠j := by intro h;exact he (congrArg x h)
  have hu : x j=1-x i ∧ x i=1-x j := by
    rcases bit_cases (x i) with h|h <;> rcases bit_cases (x j) with g|g <;>
      simp [h,g] at he ⊢
  funext a
  by_cases ha : a=i
  · subst a; simp only [Function.comp_apply,Equiv.swap_apply_left,toggle,hn,
      ite_false,ite_true,hu.1]
  by_cases hb : a=j
  · subst a; simp only [Function.comp_apply,Equiv.swap_apply_right,toggle,Ne.symm hn,
      ite_false,ite_true,hu.2]
  simp [Equiv.swap_apply_of_ne_of_ne ha hb,toggle,ha,hb]

#print axioms reorder_eq
#print axioms bit_cases
#print axioms twice_turn
#print axioms flip_bit
#print axioms double_toggle
#print axioms turn_ones
#print axioms toggle_add
#print axioms ones_perm
#print axioms toggle_perm
#print axioms swap_bits
#print axioms swap_unequal
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def diff (i j : Fin n) (f : State n) (x : Bits n) :=
    f x-f (x ∘ Equiv.swap i j)
noncomputable def cost (i j : Fin n) (f : State n) :=
    ∑ x,f x * diff i j f x

theorem swap_twice (i j : Fin n) (x : Bits n) :
    x ∘ Equiv.swap i j ∘ Equiv.swap i j=x := by
  funext t
  simp

theorem diff_flip (i j : Fin n) (f : State n) (x : Bits n) :
    diff i j f (x ∘ Equiv.swap i j) = -diff i j f x := by
  rw [diff,diff,Function.comp_assoc,swap_twice,neg_sub]

theorem cost_reverse (i j : Fin n) (f : State n) : cost i j f=cost j i f := by
  simp only [cost,diff,Equiv.swap_comm i j]

theorem cost_self (i : Fin n) (f : State n) : cost i i f=0 := by
  simp [cost,diff]

theorem cost_twice (i j : Fin n) (f : State n) :
    2*cost i j f=∑ x,(diff i j f x)^2 := by
  have hr : cost i j f=∑ x,-(f (x ∘ Equiv.swap i j))*diff i j f x := by
    unfold cost
    rw [←Equiv.sum_comp (reorder (Equiv.swap i j)) (fun x => f x*diff i j f x)]
    simp only [reorder_eq,diff_flip,mul_neg,neg_mul]
  rw [two_mul]
  conv_lhs => rhs;rw [hr]
  unfold cost
  rw [←sum_add_distrib]
  apply sum_congr rfl
  intro x _
  unfold diff
  ring

theorem cost_nonneg (i j : Fin n) (f : State n) : 0 ≤ cost i j f := by
  have h : 0 ≤ ∑ x,(diff i j f x)^2 := sum_nonneg fun _ _ => sq_nonneg _
  linarith only [h,cost_twice i j f]

theorem cost_zero (i j : Fin n) (f : State n) :
    cost i j f=0 ↔ ∀ x, f (x ∘ Equiv.swap i j)=f x := by
  constructor
  · intro h x
    have h' := cost_twice i j f
    rw [h,mul_zero,eq_comm] at h'
    have he := (sum_eq_zero_iff_of_nonneg (fun u _ => sq_nonneg (diff i j f u))).mp h'
    exact (sub_eq_zero.mp (sq_eq_zero_iff.mp (he x (mem_univ x)))).symm
  · intro h
    simp [cost,diff,h]

/-- Pick one endpoint from each pair on which the two bits differ. -/
theorem cut_cost (i j : Fin n) (f : State n) (p : Bits n → Prop)
    [DecidablePred p] (cut : ∀ x, x i ≠ x j → (p (x ∘ Equiv.swap i j) ↔ ¬p x)) :
    cost i j f=∑ x,if p x then (diff i j f x)^2 else 0 := by
  let g (x) := if p x then (diff i j f x)^2 else 0
  have he (x) : g x+g (x ∘ Equiv.swap i j)=(diff i j f x)^2 := by
    by_cases h : x i=x j
    · simp [g,diff,swap_bits i j x h]
    · simp only [g,cut x h,diff_flip,neg_sq]
      by_cases hp : p x <;> simp [hp]
  have hs := cost_twice i j f
  simp_rw [←he] at hs
  have hx : (∑ x,g (x ∘ Equiv.swap i j))=∑ x,g x :=
    Equiv.sum_comp (reorder (Equiv.swap i j)) g
  rw [sum_add_distrib,hx] at hs
  change cost i j f = ∑ x,g x
  linarith only [hs]

#print axioms swap_twice
#print axioms diff_flip
#print axioms cost_reverse
#print axioms cost_self
#print axioms cost_twice
#print axioms cost_nonneg
#print axioms cost_zero
#print axioms cut_cost
end QubitExchange

namespace QubitExchange
open Finset

variable {n : ℕ}

theorem orientation (a b c : Fin 2) (h : a≠b) : c=a ↔ c≠b := by
  omega

theorem complement_equal (a b : Fin 2) : 1-a=b ↔ a≠b := by
  rcases bit_cases a with h|h <;> rcases bit_cases b with e|e <;> norm_num [h,e]

theorem on_three (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (f : State n) :
    cost i j f = ∑ x, if x i=x j ∧ x j=x k then
      (f (toggle i x)-f (toggle j x))^2 else 0 := by
  let p : Bits n → Prop := fun x => x i≠x j ∧ x j=x k
  let _ : DecidablePred p := fun x => by unfold p; infer_instance
  have h (x : Bits n) (hx : x i≠x j) : p (x ∘ Equiv.swap i j) ↔ ¬p x := by
    have hs : Equiv.swap i j k=k := Equiv.swap_apply_of_ne_of_ne (Ne.symm hik) (Ne.symm hjk)
    simp only [p,Function.comp_apply,Equiv.swap_apply_left,Equiv.swap_apply_right,hs]
    have he := orientation (x i) (x j) (x k) hx
    grind
  rw [cut_cost i j f p h]
  rw [←Equiv.sum_comp (togglePerm i) (fun x => if p x then (diff i j f x)^2 else 0)]
  apply sum_congr rfl
  intro x _
  have h1 : toggle i x j=x j := by simp [toggle,Ne.symm hij]
  have h2 : toggle i x k=x k := by simp [toggle,Ne.symm hik]
  have he : p (toggle i x) ↔ (x i=x j ∧ x j=x k) := by
    simp only [p,h1,h2,flip_bit,ne_eq,complement_equal,not_not]
  have hp : togglePerm i x=toggle i x := rfl
  simp only [hp,he]
  split
  · rename_i hgood
    have ho := (he.mpr hgood).1
    rw [diff,swap_unequal i j (toggle i x) ho,double_toggle]
  · rfl

noncomputable def cluster (i j k l : Fin n) (f : State n) (x : Bits n) :=
   if x i=x j ∧ x j=x k then f (toggle l x) else 0

theorem three_squares (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (f : State n) :
    cost i j f = sq (cluster i j k i f-cluster i j k j f) ∧
    cost i k f = sq (cluster i j k i f-cluster i j k k f) ∧
    cost k j f = sq (cluster i j k k f-cluster i j k j f) := by
  rw [on_three i j k hij hik hjk,on_three i k j hik hij (Ne.symm hjk),
    on_three k j i (Ne.symm hjk) (Ne.symm hik) (Ne.symm hij)]
  simp only [dot_sq,Pi.sub_apply,cluster]
  refine ⟨sum_congr rfl ?_,sum_congr rfl ?_,sum_congr rfl ?_⟩ <;>
    intro x _ <;> split_ifs <;> norm_num <;> grind

#print axioms orientation
#print axioms complement_equal
#print axioms on_three
#print axioms three_squares
end QubitExchange

namespace QubitExchange
open Finset

variable {α : Type} [Fintype α]
theorem cauchy (f g : α → ℝ) :
    f ⬝ᵥ g ≤ Real.sqrt (sq f)*Real.sqrt (sq g) := by
  have h : (f ⬝ᵥ g)^2 ≤ sq f * sq g := by
    rw [dot_sq,dot_sq]
    exact sum_mul_sq_le_sq_mul_sq univ f g
  rw [←Real.sqrt_mul (show 0≤sq f from dot_pos f)]
  exact (le_abs_self _).trans (by simpa only [Real.sqrt_sq_eq_abs] using Real.sqrt_le_sqrt h)

theorem triangle_sq (f g : α → ℝ) :
    Real.sqrt (sq (f+g)) ≤ Real.sqrt (sq f)+Real.sqrt (sq g) := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity,?_⟩
  have x := Real.sq_sqrt (show 0≤sq f from dot_pos f)
  have y := Real.sq_sqrt (show 0≤sq g from dot_pos g)
  have h : sq (f+g)=sq f+sq g+2*(f ⬝ᵥ g) := by
    unfold sq
    rw [add_dotProduct,dotProduct_add,dotProduct_add,dotProduct_comm g f]
    ring
  linarith only [x,y,h,cauchy f g]

variable {n : ℕ}
noncomputable def distance (f : State n) (i j : Fin n) := Real.sqrt (cost i j f)
theorem distance_comm (f : State n) (i j : Fin n) :
    distance f i j=distance f j i := by rw [distance,distance,cost_reverse]
theorem distance_diag (f : State n) (i : Fin n) :
    distance f i i=0 := by simp [distance,cost_self]

theorem distance_sq (f : State n) (i j : Fin n) : distance f i j ^ 2 = cost i j f :=
  Real.sq_sqrt (cost_nonneg _ _ _)

theorem swap_triangle (f : State n) (i j k : Fin n) :
    distance f i j ≤ distance f i k+distance f k j := by
  by_cases hij : i=j
  · subst j
    rw [distance_diag]
    unfold distance
    positivity
  by_cases hik : i=k
  · subst k
    rw [distance_diag,zero_add]
  by_cases hjk : j=k
  · subst k
    rw [distance_diag,add_zero]
  obtain ⟨ha,hb,hc⟩ := three_squares i j k hij hik hjk f
  unfold distance
  rw [ha,hb,hc]
  have h := triangle_sq (cluster i j k i f-cluster i j k k f)
    (cluster i j k k f-cluster i j k j f)
  rw [sub_add_sub_cancel] at h
  exact h

theorem path_two (f : State n) (i j k : Fin n) (a b : ℝ)
    (ha : 0<a) (hb : 0<b) :
    cost i j f/(a+b) ≤ cost i k f/a + cost k j f/b := by
  rw [←distance_sq,←distance_sq,←distance_sq]
  have h := pow_le_pow_left₀ (show 0 ≤ distance f i j by unfold distance;positivity)
    (swap_triangle f i j k) 2
  field_simp
  linarith only [mul_le_mul_of_nonneg_right h (mul_pos ha hb).le,
    sq_nonneg (b*distance f i k-a*distance f k j)]

#print axioms cauchy
#print axioms triangle_sq
#print axioms distance_comm
#print axioms distance_diag
#print axioms distance_sq
#print axioms swap_triangle
#print axioms path_two
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def link (f : State n) (j : ℕ) :=
   if h : j+1<n then distance f ⟨j,by omega⟩ ⟨j+1,h⟩ else 0

noncomputable def coordinate (f : State n) (i : Fin n) :=
    ∑ j∈range i.val,link f j

theorem neighbor (f : State n) (i j : Fin n) (h : i.val+1=j.val) :
    coordinate f j = coordinate f i + distance f i j := by
  have hj : i.val+1<n := by omega
  have eq : link f i.val=distance f i j := by
    unfold link
    rw [dite_eq_left hj]
    congr 1
    exact Fin.ext h
  unfold coordinate
  rw [←h,sum_range_succ,eq]

theorem line_route (f : State n) (i : Fin n) (k : ℕ) (h : i.val≤k) (hk : k<n) :
    distance f i ⟨k,hk⟩ ≤ coordinate f ⟨k,hk⟩ - coordinate f i := by
  induction k, h using Nat.le_induction with
  | base =>
    change distance f i i ≤ coordinate f i - coordinate f i
    rw [distance_diag,sub_self]
  | succ k _ ih =>
    have hv : k<n := by omega
    have h' := ih hv
    have z := neighbor f ⟨k,hv⟩ ⟨k+1,hk⟩ rfl
    linarith only [h',z,swap_triangle f i ⟨k+1,hk⟩ ⟨k,hv⟩]

theorem directed_cost (f : State n) (i j : Fin n) (h : i.val≤j.val) :
    cost i j f ≤ (coordinate f i - coordinate f j)^2 := by
  have h' := line_route f i j.val h j.isLt
  have hd : 0 ≤ distance f i j := Real.sqrt_nonneg _
  rw [←distance_sq,sub_sq_comm]
  exact pow_le_pow_left₀ hd h' 2

theorem cost_line (f : State n) (i j : Fin n) :
    cost i j f ≤ (coordinate f i - coordinate f j)^2 := by
  rcases le_total i.val j.val with h|h
  · exact directed_cost f i j h
  · rw [cost_reverse,sub_sq_comm]
    exact directed_cost f j i h

noncomputable def chainCost (f : State n) :=
   (∑ i,∑ j,step i j*cost i j f)/2

theorem chain_form (f : State n) :
    chainCost f = coordinate f ⬝ᵥ line n *ᵥ coordinate f := by
  rw [chainCost,line_form]
  congr 1
  refine sum_congr rfl ?_
  intro i _
  apply sum_congr rfl
  intro j _
  by_cases h : i.val+1=j.val
  · rw [neighbor f i j h,sub_sq_comm,add_sub_cancel_left,distance_sq]
  · simp [step,h]

#print axioms neighbor
#print axioms line_route
#print axioms directed_cost
#print axioms cost_line
#print axioms chain_form
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem pair_square_sum (f : Fin n → ℝ) :
    (∑ i,∑ j,(f i-f j)^2) = 2*n*(f ⬝ᵥ f)-2*(∑ i,f i)^2 := by
  change _ = 2*n*sq f-_
  rw [dot_sq]
  have e (i j) : (f i-f j)^2 = (f i)^2+(f j)^2-2*f i*f j := by ring
  simp only [e,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    nsmul_eq_mul,←mul_sum,←sum_mul]
  ring

theorem pair_variance (hn : 1≤n) (f : Fin n → ℝ) :
    (∑ i,∑ j,(f i-f j)^2) = 2*n*variance f := by
  rw [pair_square_sum,variance]
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  field_simp

noncomputable def allCost (f : State n) := ∑ i,∑ j,cost i j f

theorem joint_comparison (hn : 1≤n) (f : State n) :
    gap n * allCost f ≤ 2*n*chainCost f := by
  have h : allCost f ≤ ∑ i,∑ j,(coordinate f i-coordinate f j)^2 :=
    sum_le_sum (fun i _ => sum_le_sum (fun j _ => cost_line f i j))
  rw [pair_variance hn] at h
  apply (mul_le_mul_of_nonneg_left h (gap_pos hn).le).trans
  rw [chain_form,←mul_assoc,mul_comm (gap n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (sharp_line hn (coordinate f)).1 (by positivity)

theorem needs_complete (hn : 1≤n) (f : State n) (hl : 2*n*sq f ≤ allCost f) :
    gap n * sq f ≤ chainCost f := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)*n by positivity)
  linarith only [joint_comparison hn f,mul_le_mul_of_nonneg_left hl (gap_pos hn).le]

#print axioms pair_square_sum
#print axioms pair_variance
#print axioms joint_comparison
#print axioms needs_complete
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}
abbrev SitePerm (n : ℕ) := Equiv.Perm (Fin n)
abbrev Operator (n : ℕ) := Matrix (Bits n) (Bits n) ℝ

noncomputable def permOp (p : SitePerm n) : Operator n :=
    Matrix.of fun x y => if y=x ∘ p then 1 else 0

noncomputable def bond (i j : Fin n) : Operator n := 1 - permOp (Equiv.swap i j)

theorem perm_act (p : SitePerm n) (f : State n) :
    permOp p *ᵥ f = fun x => f (x ∘ p) := by
  funext x
  simp [permOp,mulVec,dotProduct]

theorem perm_transpose (p : SitePerm n) : (permOp p)ᵀ=permOp p⁻¹ := by
  ext x y
  have h : x=y ∘ p ↔ y=x ∘ p.symm := by
    constructor
    · rintro rfl
      funext i
      simp
    · rintro rfl
      funext i
      simp
  simp [permOp,h]

theorem bond_symm (i j : Fin n) : (bond i j)ᵀ=bond i j := by
  simp [bond,perm_transpose]

theorem bond_act (i j : Fin n) (f : State n) : bond i j *ᵥ f=diff i j f := by
  rw [bond,sub_mulVec,one_mulVec,perm_act]
  rfl

theorem bond_form (i j : Fin n) (f : State n) :
    f ⬝ᵥ bond i j *ᵥ f=cost i j f := by
  rw [bond_act]
  rfl

def equivariant (T : State n →ₗ[ℝ] State n) : Prop :=
  ∀ (p : SitePerm n) (f : State n), T (fun x => f (x ∘ p)) = fun x => T f (x ∘ p)

def compatible (A : Operator n) : Prop :=
  ∀ T : State n →ₗ[ℝ] State n, equivariant T → ∀ f : State n, A *ᵥ T f=T (A *ᵥ f)

theorem perm_compatible (p : SitePerm n) : compatible (permOp p) := by
  intro T h f
  rw [perm_act,perm_act,h p f]

theorem one_compatible (n : ℕ) : compatible (1 : Operator n) := by
  intro T _ f
  rw [one_mulVec,one_mulVec]

theorem compatible.sub {A B : Operator n} (h : compatible A) (g : compatible B) :
    compatible (A-B) := by
  intro T he f
  rw [sub_mulVec,sub_mulVec,h T he,g T he,map_sub]

theorem compatible.smul {A : Operator n} (h : compatible A) (c : ℝ) :
    compatible (c • A) := by
  intro T he f
  rw [smul_mulVec,smul_mulVec,h T he,map_smul]

theorem compatible.sum {ι : Type} (s : Finset ι) (F : ι → Operator n)
    (h : ∀ i,compatible (F i)) : compatible (∑ i ∈ s,F i) := by
  intro T he f
  rw [sum_mulVec,sum_mulVec,map_sum]
  exact sum_congr rfl (fun i _ => h i T he f)

theorem bond_compatible (i j : Fin n) : compatible (bond i j) :=
  (one_compatible n).sub (perm_compatible _)

#print axioms perm_act
#print axioms perm_transpose
#print axioms bond_symm
#print axioms bond_act
#print axioms bond_form
#print axioms perm_compatible
#print axioms one_compatible
#print axioms compatible.sub
#print axioms compatible.smul
#print axioms compatible.sum
#print axioms bond_compatible
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n t : ℕ}

noncomputable def layer (n t : ℕ) : State n →ₗ[ℝ] State n where
  toFun f x := if ones x=t then f x else 0
  map_add' f g := by
    funext x
    by_cases h : ones x=t <;> simp [h]
  map_smul' c f := by
    funext x
    by_cases h : ones x=t <;> simp [h]

noncomputable def flipAll (n : ℕ) : State n →ₗ[ℝ] State n where
  toFun f x := f (turn x)
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

noncomputable def up (f : State n) (x : Bits n) (i : Fin n) :=
  if x i=0 then f (toggle i x) else 0

noncomputable def occupied (f : State n) (x : Bits n) (i : Fin n) :=
  if x i=1 then f x else 0

noncomputable def lower (n : ℕ) : State n →ₗ[ℝ] State n where
  toFun f x := ∑ i,up f x i
  map_add' f g := by
    funext x
    change (∑ i,up (f+g) x i)=(∑ i,up f x i)+(∑ i,up g x i)
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro i _
    by_cases h : x i=0 <;> simp [up,h]
  map_smul' c f := by
    funext x
    change (∑ i,up (c • f) x i)=c*(∑ i,up f x i)
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    by_cases h : x i=0 <;> simp [up,h]

theorem layer_equiv (n t : ℕ) : equivariant (layer n t) := by
  intro p f
  funext x
  simp [layer,ones_perm]

theorem flip_equiv (n : ℕ) : equivariant (flipAll n) := by
  intro p f
  rfl

theorem lower_equiv (n : ℕ) : equivariant (lower n) := by
  intro p f
  funext x
  change (∑ i,up (fun z => f (z ∘ p)) x i)=∑ i,up f (x ∘ p) i
  rw [←Equiv.sum_comp p (fun i => up (fun z => f (z ∘ p)) x i)]
  simp only [up,toggle_perm,Function.comp_apply]

def onLayer (t : ℕ) (f : State n) : Prop := ∀ x, ones x≠t → f x=0

structure Lowest (t : ℕ) (f : State n) : Prop where
  small : 2*t≤n
  supported : onLayer t f
  killed : ∀ x, ∑ i,up f x i=0

theorem eigen_map {A : Operator n} {T : State n →ₗ[ℝ] State n}
    (h : compatible A) (g : equivariant T) {f : State n} {r : ℝ}
    (e : A *ᵥ f=r • f) : A *ᵥ T f=r • T f := by
  rw [h T g,e,map_smul]

#print axioms layer_equiv
#print axioms flip_equiv
#print axioms lower_equiv
#print axioms eigen_map
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

/-- At every real eigenvalue one may select a nonzero eigenvector
of minimal occupation number. No diagonalization of a layer is needed. -/
theorem lowest_eigen {A : Operator n} (h : compatible A) {r : ℝ}
    {v : State n} (e : A *ᵥ v=r • v) (hv : v ≠ 0) :
    ∃ (t : ℕ) (f : State n), Lowest t f ∧ A *ᵥ f=r • f ∧ f≠0 := by
  classical
  let P (t : ℕ) := ∃ (g : State n) (x : Bits n), A *ᵥ g=r • g ∧ g x≠0 ∧ ones x=t
  have E : ∃ t,P t := by
    obtain ⟨x,hx⟩ := Function.ne_iff.mp hv
    exact ⟨ones x,v,x,e,hx,rfl⟩
  let t := Nat.find E
  obtain ⟨g,x,eg,hx,wt⟩ : P t := Nat.find_spec E
  let f := layer n t g
  have hf : f x≠0 := by simpa [f,layer,wt] using hx
  have hf0 : f≠0 := by intro he; exact hf (congrFun he x)
  have ef : A *ᵥ f=r • f := eigen_map h (layer_equiv n t) eg
  have hs : onLayer t f := by
    intro y hy
    simp [f,layer,hy]
  have hm {u : State n} (eu : A *ᵥ u=r • u) {y : Bits n} (hy : u y≠0) :
      t≤ones y := Nat.find_min' E ⟨u,y,eu,hy,rfl⟩
  refine ⟨t,f,⟨?_,hs,?_⟩,ef,hf0⟩
  · have hy : (flipAll n g) (turn x)≠0 := by simpa [flipAll,twice_turn] using hx
    have := hm (eigen_map h (flip_equiv n) eg) hy
    have := turn_ones x
    omega
  · intro y
    by_contra hy
    have hty : t≤ones y := hm (eigen_map h (lower_equiv n) ef) (y:=y) hy
    obtain ⟨i,_,hi⟩ := exists_ne_zero_of_sum_ne_zero hy
    by_cases hb : y i=0
    · have he : ones (toggle i y)≠t := by rw [toggle_add i y hb]; omega
      simp [up,hs _ he] at hi
    · simp [up,hb] at hi

theorem lowest_psd {A : Operator n} (h : compatible A) (hs : Aᵀ=A)
    (hp : ∀ t (f : State n), Lowest t f → 0 ≤ f ⬝ᵥ A *ᵥ f) : A.PosSemidef := by
  have hh : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  rw [hh.posSemidef_iff_eigenvalues_nonneg]
  intro i
  have hv : (hh.eigenvectorBasis i).ofLp≠0 := by
    intro h0
    apply hh.eigenvectorBasis.orthonormal.ne_zero i
    ext j
    exact congrFun h0 j
  obtain ⟨t,f,L,ef,hf⟩ := lowest_eigen h (hh.mulVec_eigenvectorBasis i) hv
  have hpos : 0 < f ⬝ᵥ f :=
    lt_of_le_of_ne (dot_pos f) (Ne.symm (mt dotProduct_self_eq_zero.mp hf))
  have he := hp t f L
  rw [ef,dotProduct_smul,smul_eq_mul] at he
  exact nonneg_of_mul_nonneg_left he hpos

theorem lowest_form {A : Operator n} (h : compatible A) (hs : Aᵀ=A)
    (hp : ∀ t (f : State n), Lowest t f → 0 ≤ f ⬝ᵥ A *ᵥ f) (v : State n) :
    0 ≤ v ⬝ᵥ A *ᵥ v := by
  simpa using (lowest_psd h hs hp).dotProduct_mulVec_nonneg v

#print axioms lowest_eigen
#print axioms lowest_psd
#print axioms lowest_form
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n t : ℕ}

theorem up_total (f : State n) (i : Fin n) :
    (∑ x,(up f x i)^2)=∑ x,(occupied f x i)^2 := by
  rw [←Equiv.sum_comp (togglePerm i) (fun x => (occupied f x i)^2)]
  apply sum_congr rfl
  intro x _
  change _ = (occupied f (toggle i x) i)^2
  rcases bit_cases (x i) with h|h <;> simp [up,occupied,flip_bit,h]

theorem occ_entry (f : State n) (x : Bits n) (i : Fin n) :
    occupied f x i=(x i).val*f x ∧ (occupied f x i)^2=(x i).val*(f x)^2 := by
  rcases bit_cases (x i) with h|h <;> simp [occupied,h]

theorem occ_row (f : State n) (x : Bits n) :
    (∑ i, occupied f x i)=ones x*f x ∧ sq (occupied f x)=ones x*(f x)^2 := by
  constructor
  · simp only [(occ_entry f x _).1,←sum_mul,ones,Nat.cast_sum]
  · simp only [dot_sq,(occ_entry f x _).2,←sum_mul,ones,Nat.cast_sum]

theorem occ_weight {f : State n} (hl : onLayer t f) (x : Bits n) :
    (∑ i, occupied f x i)=t*f x ∧ sq (occupied f x)=t*(f x)^2 := by
  rw [(occ_row f x).1,(occ_row f x).2]
  by_cases h : ones x=t
  · rw [h]; exact ⟨rfl,rfl⟩
  · simp [hl x h]

theorem occ_mass {f : State n} (hl : onLayer t f) :
    (∑ x,sq (occupied f x))=t*sq f := by
  rw [dot_sq f,mul_sum]
  exact sum_congr rfl fun x _ => (occ_weight hl x).2

theorem up_mass {f : State n} (hl : onLayer t f) :
    (∑ x,sq (up f x))=t*sq f := by
  rw [←occ_mass hl]
  simp only [dot_sq]
  rw [sum_comm, sum_comm (f:=fun x i => (occupied f x i)^2)]
  exact sum_congr rfl fun i _ => up_total f i

theorem empty_fixed (f : State n) (hl : onLayer 0 f)
    (p : SitePerm n) (x : Bits n) : f (x ∘ p)=f x := by
  by_cases h : ones x=0
  · have h0 : ∀ i, x i=0 := by
      have hz := (sum_eq_zero_iff_of_nonneg (s:=univ)
        (fun i _ => Nat.zero_le (x i).val)).mp h
      exact fun i => Fin.ext (hz i (mem_univ i))
    have eq : x ∘ p=x := by funext i; simp [h0]
    rw [eq]
  · rw [hl _ (by rw [ones_perm];exact h),hl x h]

#print axioms up_total
#print axioms occ_entry
#print axioms occ_row
#print axioms occ_weight
#print axioms occ_mass
#print axioms up_mass
#print axioms empty_fixed
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def missing (f : State n) (x : Bits n) (i j : Fin n) :=
  if x j=1 then (up f x i)^2 else 0

theorem missing_sum (f : State n) (i j : Fin n) (hij : i≠j) :
    (∑ x,missing f x i j) = ∑ x,occupied f x i*occupied f x j := by
  rw [←Equiv.sum_comp (togglePerm i) (fun x => occupied f x i*occupied f x j)]
  apply sum_congr rfl
  intro x _
  change _ = occupied f (toggle i x) i*occupied f (toggle i x) j
  have h : toggle i x j=x j := by simp [toggle,Ne.symm hij]
  rcases bit_cases (x i) with hi|hi <;> rcases bit_cases (x j) with hj|hj <;>
    simp [missing,up,occupied,flip_bit,h,hi,hj,pow_two]

theorem oriented (f : State n) (i j : Fin n) :
    cost i j f=∑ x,if x i=1 ∧ x j=0 then (diff i j f x)^2 else 0 := by
  apply cut_cost i j f (fun x => x i=1 ∧ x j=0)
  intro x hx
  rcases bit_cases (x i) with hi|hi <;> rcases bit_cases (x j) with hj|hj <;>
    simp [hi,hj] at hx ⊢

theorem separate (f : State n) (i j : Fin n) (hij : i≠j) (x : Bits n) :
    (up f x i-up f x j)^2 =
      (if toggle i x i=1 ∧ toggle i x j=0 then (diff i j f (toggle i x))^2 else 0)
      +missing f x i j+missing f x j i := by
  have h : toggle i x j=x j := by simp [toggle,Ne.symm hij]
  rcases bit_cases (x i) with hi|hi <;> rcases bit_cases (x j) with hj|hj
  · have he : toggle i x i≠toggle i x j := by simp [flip_bit,h,hi,hj]
    simp [up,missing,h,hi,hj,diff,swap_unequal i j _ he,double_toggle,flip_bit]
  · simp [up,missing,h,hi,hj,flip_bit]
  · simp [up,missing,h,hi,hj,flip_bit]
  · simp [up,missing,h,hi,hj,flip_bit]

noncomputable def pairTerm (f : State n) (x : Bits n) (i j : Fin n) :=
  (up f x i-up f x j)^2-2*(occupied f x i*occupied f x j) +
    if i=j then 2*(occupied f x i)^2 else 0

theorem pair_identity (f : State n) (i j : Fin n) :
    cost i j f=∑ x,pairTerm f x i j := by
  by_cases hij : i=j
  · subst j
    simp [cost_self,pairTerm,pow_two]
  have h' : (∑ x,(up f x i-up f x j)^2)=
      cost i j f+2*(∑ x, occupied f x i*occupied f x j) := by
    rw [oriented,←Equiv.sum_comp (togglePerm i)
      (fun x => if x i=1 ∧ x j=0 then (diff i j f x)^2 else 0)]
    simp only [separate f i j hij,sum_add_distrib,missing_sum f i j hij,
      missing_sum f j i (Ne.symm hij),mul_comm (occupied f _ j)]
    change _ = (∑ x, if toggle i x i=1 ∧ toggle i x j=0 then
       (diff i j f (toggle i x))^2 else 0)+_
    ring
  simp only [pairTerm,hij,ite_false,add_zero,sum_sub_distrib,←mul_sum,h',add_sub_cancel_right]

#print axioms missing_sum
#print axioms oriented
#print axioms separate
#print axioms pair_identity
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n t : ℕ}

theorem pair_total {f : State n} (hl : Lowest t f) (x : Bits n) :
    (∑ i,∑ j,pairTerm f x i j) =
      2*n*sq (up f x)-2*(t*f x)^2+2*sq (occupied f x) := by
  have hd : (∑ i,∑ j, if i=j then 2*(occupied f x i)^2 else 0)=2*sq (occupied f x) := by
    rw [dot_sq,mul_sum]
    simp
  simp only [pairTerm,sum_add_distrib,sum_sub_distrib,hd,pair_square_sum,hl.killed,
    ←mul_sum,←sum_mul,(occ_weight hl.supported x).1,sq]
  ring

theorem complete_low {f : State n} (hl : Lowest t f) :
    allCost f = 2*t*((n:ℝ)-t+1)*sq f := by
  have e : allCost f=∑ x,∑ i,∑ j,pairTerm f x i j := by
    simp only [allCost,pair_identity]
    rw [sum_comm (s:=univ) (t:=univ) (f:=fun x i => ∑ j,pairTerm f x i j)]
    exact sum_congr rfl fun _ _ => sum_comm
  rw [e]
  simp only [pair_total hl,sum_add_distrib,sum_sub_distrib,mul_pow,←mul_sum,
    up_mass hl.supported,occ_mass hl.supported,←dot_sq]
  ring

theorem complete_positive {f : State n} (hl : Lowest t f) (ht : 1≤t) :
    2*n*sq f ≤ allCost f := by
  rw [complete_low hl]
  have ha : (1:ℝ)≤t := by exact_mod_cast ht
  have hb : (t:ℝ)≤n := by
    have h := hl.small
    exact_mod_cast (show t≤n by omega)
  apply mul_le_mul_of_nonneg_right _ (dot_pos f)
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hb)]

#print axioms pair_total
#print axioms complete_low
#print axioms complete_positive
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def countPerm (n : ℕ) : ℝ := Fintype.card (SitePerm n)

noncomputable def meanOp (n : ℕ) : Operator n :=
    (countPerm n)⁻¹ • ∑ p : SitePerm n,permOp p

theorem count_pos (n : ℕ) : 0 < countPerm n := by
  unfold countPerm
  exact_mod_cast (Fintype.card_pos (α:=SitePerm n))

theorem mean_symm (n : ℕ) : (meanOp n)ᵀ=meanOp n := by
  simp only [meanOp,transpose_smul,transpose_sum,perm_transpose]
  exact congrArg ((countPerm n)⁻¹ • ·) (Equiv.sum_comp (Equiv.inv (SitePerm n)) permOp)

theorem mean_compatible (n : ℕ) : compatible (meanOp n) :=
  (compatible.sum univ permOp (fun p => perm_compatible p)).smul _

theorem mean_act (f : State n) : meanOp n *ᵥ f =
    (countPerm n)⁻¹ • (∑ p : SitePerm n, fun x => f (x ∘ p)) := by
  simp only [meanOp,smul_mulVec,sum_mulVec,perm_act]

theorem mean_fixed (f : State n) (h : ∀ (p : SitePerm n) (x : Bits n),f (x ∘ p)=f x) :
    meanOp n *ᵥ f=f := by
  have e (p : SitePerm n) : (fun x => f (x ∘ p))=f := funext (h p)
  rw [mean_act]
  simp only [e,sum_const,card_univ]
  rw [←Nat.cast_smul_eq_nsmul ℝ,smul_smul]
  change ((countPerm n)⁻¹ * countPerm n) • f=f
  rw [inv_mul_cancel₀ (count_pos n).ne',one_smul]

theorem mean_invariant (f : State n) (p : SitePerm n) (x : Bits n) :
    (meanOp n *ᵥ f) (x ∘ p)=(meanOp n *ᵥ f) x := by
  rw [mean_act,Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,Finset.sum_apply]
  exact congrArg ((countPerm n)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulLeft p) (fun q : SitePerm n => f (x ∘ q)))

theorem mean_input (f : State n) (p : SitePerm n) :
    meanOp n *ᵥ (fun x => f (x ∘ p))=meanOp n *ᵥ f := by
  funext x
  rw [mean_act,mean_act,Pi.smul_apply,Pi.smul_apply,Finset.sum_apply,Finset.sum_apply]
  exact congrArg ((countPerm n)⁻¹ • ·)
    (Equiv.sum_comp (Equiv.mulRight p) (fun q : SitePerm n => f (x ∘ q)))

theorem mean_square (f : State n) :
    f ⬝ᵥ meanOp n *ᵥ f = sq (meanOp n *ᵥ f) := by
  have e : meanOp n *ᵥ (meanOp n *ᵥ f)=meanOp n *ᵥ f :=
    mean_fixed _ (mean_invariant f)
  rw [sq,←symmetry_dot _ (mean_symm n) f (meanOp n *ᵥ f),e]

#print axioms count_pos
#print axioms mean_symm
#print axioms mean_compatible
#print axioms mean_act
#print axioms mean_fixed
#print axioms mean_invariant
#print axioms mean_input
#print axioms mean_square
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def totalOp (n : ℕ) : Operator n := ∑ i,∑ j,bond i j

theorem total_compatible (n : ℕ) : compatible (totalOp n) :=
  compatible.sum univ _ fun i => compatible.sum univ _ fun j => bond_compatible i j

theorem total_symm (n : ℕ) : (totalOp n)ᵀ=totalOp n := by
  simp only [totalOp,transpose_sum,bond_symm]

theorem total_form (f : State n) : f ⬝ᵥ totalOp n *ᵥ f=allCost f := by
  simp only [totalOp,sum_mulVec,dotProduct_sum,bond_form,allCost]

theorem complete_gap (v : State n) :
    2*n*(sq v-sq (meanOp n *ᵥ v)) ≤ allCost v := by
  let A : Operator n := totalOp n - ((2:ℝ)*n) • (1-meanOp n)
  have h : compatible A :=
    (total_compatible n).sub (((one_compatible n).sub (mean_compatible n)).smul _)
  have hs : Aᵀ=A := by
    simp only [A,transpose_sub,transpose_smul,transpose_one,total_symm,mean_symm]
  have form (f : State n) :
      f ⬝ᵥ A *ᵥ f=allCost f-2*n*(sq f-sq (meanOp n *ᵥ f)) := by
    simp only [A,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
      smul_eq_mul,total_form,mean_square]
    rfl
  suffices hp : ∀ t (f : State n), Lowest t f → 0 ≤ f ⬝ᵥ A *ᵥ f by
    have h0 := lowest_form h hs hp v
    rwa [form,sub_nonneg] at h0
  intro t f L
  rw [form,sub_nonneg]
  by_cases ht : t=0
  · subst t
    rw [mean_fixed f (empty_fixed f L.supported),sub_self,mul_zero]
    exact sum_nonneg fun i _ => sum_nonneg fun j _ => cost_nonneg i j f
  apply le_trans _ (complete_positive L (by omega))
  exact mul_le_mul_of_nonneg_left (sub_le_self _ (dot_pos _)) (by positivity)

theorem centered_path (hn : 1≤n) (f : State n)
    (h : (∑ p : SitePerm n,fun x => f (x ∘ p))=0) :
    gap n*sq f ≤ chainCost f := by
  apply needs_complete hn
  have e := complete_gap f
  rw [mean_act,h,smul_zero] at e
  simpa [sq] using e

theorem projected_path (hn : 1≤n) (f : State n) :
    gap n*(sq f-sq (meanOp n *ᵥ f)) ≤ chainCost f := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  apply le_of_mul_le_mul_left _ (show 0<(2:ℝ)*n by positivity)
  linarith only [joint_comparison hn f,mul_le_mul_of_nonneg_left (complete_gap f) (gap_pos hn).le]

#print axioms total_compatible
#print axioms total_symm
#print axioms total_form
#print axioms complete_gap
#print axioms centered_path
#print axioms projected_path
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem fixed_all {α : Type} (f : Bits n → α)
    (h : ∀ (i j : Fin n) (x : Bits n), f (x ∘ Equiv.swap i j)=f x)
    (p : SitePerm n) (x : Bits n) : f (x ∘ p)=f x := by
  induction p using Equiv.Perm.swap_induction_on generalizing x with
  | one => rfl
  | swap_mul p i j _ ih =>
    exact (ih (x ∘ Equiv.swap i j)).trans (h i j x)

theorem all_zero (f : State n) (hz : allCost f=0) :
    ∀ (p : SitePerm n) (x : Bits n),f (x ∘ p)=f x := by
  apply fixed_all
  intro i j
  have hr (a : Fin n) : 0≤∑ b,cost a b f := sum_nonneg (fun b _ => cost_nonneg a b f)
  have he := (sum_eq_zero_iff_of_nonneg (s:=univ) (fun a _ => hr a)).mp hz i (mem_univ i)
  apply (cost_zero i j f).mp
  exact (sum_eq_zero_iff_of_nonneg (fun b _ => cost_nonneg i b f)).mp he j (mem_univ j)

theorem chain_nonneg (f : State n) : 0≤chainCost f := by
  unfold chainCost
  refine div_nonneg (sum_nonneg fun i _ => sum_nonneg fun j _ => ?_) (by norm_num)
  exact mul_nonneg (by unfold step; split <;> norm_num) (cost_nonneg _ _ _)

theorem path_zero (hn : 1≤n) (f : State n) (hz : chainCost f=0) :
    ∀ (p : SitePerm n) (x : Bits n),f (x ∘ p)=f x := by
  apply all_zero
  have he := joint_comparison hn f
  rw [hz,mul_zero] at he
  exact le_antisymm (nonpos_of_mul_nonpos_right he (gap_pos hn))
    (sum_nonneg fun i _ => sum_nonneg fun j _ => cost_nonneg i j f)

theorem weak_gap (hn : 1≤n) :
    (1:ℝ)/(4*(n:ℝ)^4) ≤ gap n := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have h : (1:ℝ) ≤ n := by exact_mod_cast hn
  apply le_trans _ (gap_lower hn)
  field_simp
  nlinarith

#print axioms fixed_all
#print axioms all_zero
#print axioms chain_nonneg
#print axioms path_zero
#print axioms weak_gap
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def realPart (w : Wave n) : State n := fun x => (w x).re
noncomputable def imagPart (w : Wave n) : State n := fun x => (w x).im
noncomputable def cx (A : Operator n) : Matrix (Bits n) (Bits n) ℂ :=
  A.map Complex.ofReal
noncomputable def asWave (f : State n) : Wave n := fun x => f x
noncomputable def exchange (i j : Fin n) : Matrix (Bits n) (Bits n) ℂ :=
  Matrix.of fun x y => if y=x ∘ Equiv.swap i j then 1 else 0

theorem cx_sub (A B : Operator n) : cx (A-B)=cx A-cx B :=
  Matrix.map_sub _ Complex.ofReal_sub _ _

theorem cx_smul (c : ℝ) (A : Operator n) : cx (c • A)=(c:ℂ) • cx A := by
  ext x y
  simp [cx]

theorem cx_sum {ι : Type} (s : Finset ι) (F : ι → Operator n) :
    cx (∑ i ∈ s,F i)=∑ i ∈ s,cx (F i) := by
  ext x y
  simp [cx,Matrix.sum_apply]

theorem cx_bond (i j : Fin n) : cx (bond i j)=1-exchange i j := by
  rw [bond,cx_sub]
  have e : cx (1 : Operator n)=1 :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one
  rw [e]
  congr 1
  ext x y
  by_cases h : y=x ∘ Equiv.swap i j <;> simp [exchange,cx,permOp,h]

theorem cx_act (A : Operator n) (w : Wave n) :
    realPart (cx A *ᵥ w)=A *ᵥ realPart w ∧ imagPart (cx A *ᵥ w)=A *ᵥ imagPart w := by
  constructor <;> funext x <;>
    simp [cx,realPart,imagPart,mulVec,dotProduct,Complex.re_sum,Complex.im_sum]

theorem split_dot (v w : Wave n) :
    (star v ⬝ᵥ w).re = realPart v ⬝ᵥ realPart w + imagPart v ⬝ᵥ imagPart w := by
  simp [dotProduct,realPart,imagPart,Complex.re_sum,sum_add_distrib]

theorem cx_energy (A : Operator n) (w : Wave n) :
    energy (cx A) w=realPart w ⬝ᵥ A *ᵥ realPart w + imagPart w ⬝ᵥ A *ᵥ imagPart w := by
  rw [energy,split_dot,(cx_act A w).1,(cx_act A w).2]

theorem split_center (w : Wave n) (h : (∑ p : SitePerm n,fun x => w (x ∘ p))=0) :
    (∑ p : SitePerm n,fun x => realPart w (x ∘ p))=0 ∧
      (∑ p : SitePerm n,fun x => imagPart w (x ∘ p))=0 := by
  constructor
  · funext x
    simpa [realPart,Finset.sum_apply,Complex.re_sum] using congrArg Complex.re (congrFun h x)
  · funext x
    simpa [imagPart,Finset.sum_apply,Complex.im_sum] using congrArg Complex.im (congrFun h x)

#print axioms cx_sub
#print axioms cx_smul
#print axioms cx_sum
#print axioms cx_bond
#print axioms cx_act
#print axioms split_dot
#print axioms cx_energy
#print axioms split_center
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}
abbrev Weights (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

noncomputable def interaction (M : Weights n) : Operator n :=
  ∑ i,∑ j,M i j • bond i j

noncomputable def weighted (M : Weights n) (f : State n) :=
  ∑ i,∑ j,M i j * cost i j f

theorem interaction_symm (M : Weights n) : (interaction M)ᵀ=interaction M := by
  simp only [interaction,transpose_sum,transpose_smul,bond_symm]

theorem interaction_compatible (M : Weights n) : compatible (interaction M) :=
  compatible.sum univ _ fun i => compatible.sum univ _ fun j => (bond_compatible i j).smul _

theorem weighted_form (M : Weights n) (f : State n) :
    f ⬝ᵥ interaction M *ᵥ f=weighted M f := by
  simp only [weighted,interaction,sum_mulVec,dotProduct_sum,dotProduct_smul,
    smul_mulVec,smul_eq_mul,bond_form]

theorem weighted_sub (M N : Weights n) (f : State n) :
    weighted (M-N) f=weighted M f-weighted N f := by
  simp only [weighted,Matrix.sub_apply,sub_mul,sum_sub_distrib]

theorem weighted_smul (c : ℝ) (M : Weights n) (f : State n) :
    weighted (c • M) f=c*weighted M f := by
  simp only [weighted,Matrix.smul_apply,smul_eq_mul,mul_assoc,←mul_sum]

theorem weighted_one (f : State n) : weighted 1 f=0 := by
  simp [weighted,Matrix.one_apply,ite_mul,cost_self]

theorem interaction_cx (M : Weights n) : cx (interaction M)=
    ∑ i, ∑ j,(M i j : ℂ) • (1-exchange i j) := by
  simp only [interaction,cx_sum,cx_smul,cx_bond]

theorem interaction_fixed (M : Weights n) (f : State n)
    (h : ∀ (p : SitePerm n) (x : Bits n),f (x ∘ p)=f x) :
    interaction M *ᵥ f=0 := by
  have e (i j : Fin n) : diff i j f=0 := by funext x; simp [diff,h]
  simp only [interaction,sum_mulVec,smul_mulVec,bond_act,e,smul_zero,sum_const_zero]

theorem mean_interaction (M : Weights n) (f : State n) :
    meanOp n *ᵥ interaction M *ᵥ f=0 := by
  have e (i j : Fin n) : meanOp n *ᵥ bond i j *ᵥ f=0 := by
    rw [bond,sub_mulVec,one_mulVec,perm_act,mulVec_sub,mean_input,sub_self]
  simp only [interaction,sum_mulVec,smul_mulVec,mulVec_sum,mulVec_smul,e,smul_zero,sum_const_zero]

#print axioms interaction_symm
#print axioms interaction_compatible
#print axioms weighted_form
#print axioms weighted_sub
#print axioms weighted_smul
#print axioms weighted_one
#print axioms interaction_cx
#print axioms interaction_fixed
#print axioms mean_interaction
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def neighbors (n : ℕ) : Weights n :=
  Matrix.of fun i j => step i j/2

noncomputable def chain (n : ℕ) : Matrix (Bits n) (Bits n) ℂ :=
  ∑ i : Fin n,∑ j : Fin n,if i.val+1=j.val then
    (1/2:ℂ) • (1-exchange i j) else 0

theorem chain_equals (n : ℕ) : chain n=cx (interaction (neighbors n)) := by
  rw [interaction_cx,chain]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i.val+1=j.val <;> simp [neighbors,step,h]

theorem chain_weight (f : State n) : weighted (neighbors n) f=chainCost f := by
  simp only [weighted,neighbors,of_apply,div_mul_eq_mul_div,←sum_div,chainCost]

theorem chain_energy (w : Wave n) : energy (chain n) w =
    chainCost (realPart w)+chainCost (imagPart w) := by
  rw [chain_equals,cx_energy,weighted_form,weighted_form,chain_weight,chain_weight]

theorem quantum_kernel (hn : 1≤n) (w : Wave n) :
    chain n *ᵥ w=0 ↔ ∀ p : SitePerm n,(fun x => w (x ∘ p))=w := by
  constructor
  · intro h
    have hz : energy (chain n) w=0 := by simp [energy,h]
    rw [chain_energy] at hz
    have hr : chainCost (realPart w)=0 := by
      linarith only [hz,chain_nonneg (realPart w),chain_nonneg (imagPart w)]
    have hi : chainCost (imagPart w)=0 := by linarith only [hz,hr]
    intro p
    funext x
    exact Complex.ext (path_zero hn _ hr p x) (path_zero hn _ hi p x)
  · intro h
    have hr (p : SitePerm n) (x : Bits n) : realPart w (x ∘ p)=realPart w x :=
      congrArg Complex.re (congrFun (h p) x)
    have hi (p : SitePerm n) (x : Bits n) : imagPart w (x ∘ p)=imagPart w x :=
      congrArg Complex.im (congrFun (h p) x)
    obtain ⟨er,ei⟩ := cx_act (interaction (neighbors n)) w
    rw [interaction_fixed _ _ hr,←chain_equals] at er
    rw [interaction_fixed _ _ hi,←chain_equals] at ei
    funext x
    exact Complex.ext (congrFun er x) (congrFun ei x)

theorem sharp_quantum_path (hn : 1≤n) (w : Wave n)
    (hw : (∑ p : SitePerm n,fun x => w (x ∘ p))=0) :
    gap n * (star w ⬝ᵥ w).re ≤ energy (chain n) w := by
  rw [chain_energy,split_dot,mul_add]
  obtain ⟨hr,hi⟩ := split_center w hw
  exact add_le_add (centered_path hn _ hr) (centered_path hn _ hi)

/-- The unnormalized permutation sum and the factor 1/2 on each undirected edge. -/
theorem path_155 (n : ℕ) (hn : 2≤n) :
    (∀ w : Wave n,chain n *ᵥ w=0 ↔ ∀ p : SitePerm n,(fun x => w (x ∘ p))=w) ∧
    ∀ w : Wave n,(∑ p : SitePerm n,fun x => w (x ∘ p))=0 →
      (1/(4*(n:ℝ)^4))*(star w ⬝ᵥ w).re ≤ energy (chain n) w := by
  have h : 1≤n := by omega
  refine ⟨quantum_kernel h,fun w hw => le_trans ?_ (sharp_quantum_path h w hw)⟩
  apply mul_le_mul_of_nonneg_right (weak_gap h)
  rw [split_dot]
  exact add_nonneg (dot_pos _) (dot_pos _)

#print axioms chain_equals
#print axioms chain_weight
#print axioms chain_energy
#print axioms quantum_kernel
#print axioms sharp_quantum_path
#print axioms path_155
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def occ (x : Bits n) (i : Fin n) : ℝ := (x i).val
noncomputable def liftCoeff (w : Fin n → ℝ) : State n :=
  fun x => ∑ i, occ x i*w i

theorem occ_diff (x : Bits n) (i j k : Fin n) :
    occ x k-occ (x ∘ Equiv.swap i j) k =
     (if i=k then occ x i-occ x j else 0) - (if j=k then occ x i-occ x j else 0) := by
  by_cases h : i=k
  · subst k
    by_cases g : j=i
    · subst j; simp [occ]
    · simp [occ,g]
  by_cases g : j=k
  · subst k
    simp [occ,h]
  simp [occ,Equiv.swap_apply_of_ne_of_ne (Ne.symm h) (Ne.symm g),h,g]

theorem lift_diff (w : Fin n → ℝ) (x : Bits n) (i j : Fin n) :
    diff i j (liftCoeff w) x=(occ x i-occ x j)*(w i-w j) := by
  rw [diff,liftCoeff,liftCoeff,←sum_sub_distrib]
  simp only [←sub_mul,occ_diff]
  simp [sub_mul,ite_mul,sum_sub_distrib,mul_sub]

theorem lift_action (w : Fin n → ℝ) :
    interaction (neighbors n) *ᵥ liftCoeff w=liftCoeff (line n *ᵥ w) := by
  funext x
  simp only [interaction,neighbors,sum_mulVec,smul_mulVec,of_apply,Finset.sum_apply,
    Pi.smul_apply,smul_eq_mul,bond_act,lift_diff]
  conv_rhs => rw [liftCoeff]
  simp only [difference_action,←mul_div_assoc,mul_add,mul_sum,←sum_div,sum_add_distrib]
  rw [sum_comm (f:=fun i j => occ x i*(step j i*(w i-w j))),←sum_add_distrib]
  simp_rw [←sum_add_distrib]
  rw [sum_div]
  apply sum_congr rfl
  intro i _
  rw [sum_div]
  apply sum_congr rfl
  intro j _
  ring

theorem one_site (w : Fin n → ℝ) (i : Fin n) :
    liftCoeff w (fun j => if i=j then 1 else 0)=w i ∧
      ones (fun j => if i=j then 1 else 0)=1 := by
  have e (j : Fin n) : ((if i=j then 1 else 0 : Fin 2)).val=if i=j then 1 else 0 := by
    split <;> rfl
  simp [liftCoeff,ones,occ,e,ite_mul]

theorem lifted_mode (n : ℕ) (hn : 2≤n) :
    ∃ f : State n,f≠0 ∧ onLayer 1 f ∧
      interaction (neighbors n) *ᵥ f=gap n • f ∧
        (∑ p : SitePerm n,fun x => f (x ∘ p))=0 := by
  obtain ⟨w,h0,_,hw,_⟩ := attains n hn
  have he : interaction (neighbors n) *ᵥ liftCoeff w=gap n • liftCoeff w := by
    rw [lift_action,hw]
    funext x
    simp [liftCoeff,mul_sum,mul_left_comm]
  let f := layer n 1 (liftCoeff w)
  have hf : interaction (neighbors n) *ᵥ f=gap n • f :=
    eigen_map (interaction_compatible _) (layer_equiv n 1) he
  refine ⟨f,?_,?_,hf,?_⟩
  · intro hz
    apply h0
    funext i
    have h := congrFun hz (fun j => if i=j then 1 else 0)
    simpa only [f,layer,LinearMap.coe_mk,AddHom.coe_mk,(one_site w i).2,
      ite_true,(one_site w i).1,Pi.zero_apply] using h
  · intro x hx
    simp [f,layer,hx]
  · have h := mean_interaction (neighbors n) f
    rw [hf,mulVec_smul,mean_act,smul_smul] at h
    exact (smul_eq_zero.mp h).resolve_left (mul_ne_zero (gap_pos (by omega : 1≤n)).ne'
      (inv_ne_zero (count_pos n).ne'))

#print axioms occ_diff
#print axioms lift_diff
#print axioms lift_action
#print axioms one_site
#print axioms lifted_mode
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem wave_on_real (A : Operator n) (f : State n) :
    cx A *ᵥ asWave f=asWave (A *ᵥ f) := by
  funext x
  simp [mulVec,dotProduct,cx,asWave,Complex.ofReal_sum]

theorem path_attains (n : ℕ) (hn : 2≤n) :
    ∃ w : Wave n, 0<(star w ⬝ᵥ w).re ∧ (∀ x,ones x≠1 → w x=0) ∧
      (∑ p : SitePerm n, fun x => w (x ∘ p))=0 ∧
      chain n *ᵥ w=(gap n : ℂ) • w ∧
      energy (chain n) w=gap n*(star w ⬝ᵥ w).re := by
  obtain ⟨f,hf,hl,he,hz⟩ := lifted_mode n hn
  have hp : 0<f ⬝ᵥ f :=
    lt_of_le_of_ne (dot_pos f) (Ne.symm (mt dotProduct_self_eq_zero.mp hf))
  have hr : (star (asWave f) ⬝ᵥ asWave f).re=f ⬝ᵥ f := by
    rw [split_dot]
    simp [realPart,asWave,imagPart,dotProduct]
  have hw : chain n *ᵥ asWave f=(gap n:ℂ) • asWave f := by
    rw [chain_equals,wave_on_real,he]
    funext x
    simp [asWave]
  refine ⟨asWave f,by rwa [hr],fun x h => by simp [asWave,hl x h],?_,hw,?_⟩
  · funext x
    simpa only [Finset.sum_apply,asWave,Pi.zero_apply,Complex.ofReal_sum,
       Complex.ofReal_zero] using congrArg Complex.ofReal (congrFun hz x)
  · rw [energy,hw,dotProduct_smul,smul_eq_mul,Complex.re_ofReal_mul]

theorem best_path (n : ℕ) (hn : 2≤n) (a : ℝ) :
    (∀ w : Wave n, (∑ p : SitePerm n,fun x => w (x ∘ p))=0 →
      a*(star w ⬝ᵥ w).re ≤ energy (chain n) w) ↔ a ≤ gap n := by
  constructor
  · intro h
    obtain ⟨w,hp,_,hz,_,he⟩ := path_attains n hn
    exact le_of_mul_le_mul_right ((h w hz).trans_eq he) hp
  · intro h w hz
    apply le_trans _ (sharp_quantum_path (by omega) w hz)
    rw [split_dot]
    exact mul_le_mul_of_nonneg_right h (add_nonneg (dot_pos _) (dot_pos _))

#print axioms wave_on_real
#print axioms path_attains
#print axioms best_path
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem rotate_three (i j k : Fin n) (hij : i≠j) (hik : i≠k) (hjk : j≠k)
    (x : Bits n) :
    (x ∘ Equiv.swap i j) ∘ Equiv.swap i k=(x ∘ Equiv.swap j k) ∘ Equiv.swap i j ∧
    (x ∘ Equiv.swap i j) ∘ Equiv.swap i k=(x ∘ Equiv.swap i k) ∘ Equiv.swap j k := by
  have h1 := Ne.symm hij
  have h2 := Ne.symm hik
  have h3 := Ne.symm hjk
  constructor <;> funext a <;>
    by_cases hi : a=i <;> by_cases hj : a=j <;> by_cases hk : a=k <;>
    simp [Function.comp_apply,Equiv.swap_apply_def,hi,hj,hk,hij,hik,hjk,h1,h2,h3]

theorem alternating (i j k : Fin n) (hjk : j≠k) (f : State n) (x : Bits n) :
    f x + f ((x ∘ Equiv.swap i j) ∘ Equiv.swap i k) +
      f ((x ∘ Equiv.swap i k) ∘ Equiv.swap i j) =
    f (x ∘ Equiv.swap i j)+f (x ∘ Equiv.swap i k)+f (x ∘ Equiv.swap j k) := by
  by_cases hij : i=j
  · subst j; simp
  by_cases hik : i=k
  · subst k; simp [Equiv.swap_comm j i]; ring
  obtain ⟨e1,e2⟩ := rotate_three i j k hij hik hjk x
  obtain ⟨e3,e4⟩ := rotate_three i k j hik hij (Ne.symm hjk) x
  rw [Equiv.swap_comm k j] at e3 e4
  rcases (show x i=x j ∨ x i=x k ∨ x j=x k by omega) with a|b|c
  · rw [e4,swap_bits _ _ x a]
  · rw [e2,swap_bits _ _ x b]
    ring
  · rw [e1,e3,swap_bits _ _ x c]
    ring

theorem diff_pair (i j k : Fin n) (hjk : j≠k) (f : State n) :
    diff i j (diff i k f)+diff i k (diff i j f)=diff i j f+diff i k f-diff j k f := by
  funext x
  simp only [Pi.add_apply,Pi.sub_apply,diff]
  linear_combination alternating i j k hjk f x

theorem diff_symmetric (i j : Fin n) (f g : State n) :
    f ⬝ᵥ diff i j g = diff i j f ⬝ᵥ g := by
  rw [←bond_act,←bond_act,symmetry_dot _ (bond_symm i j)]

theorem diff_inner (i j k : Fin n) (f : State n) :
    2*(diff i j f ⬝ᵥ diff i k f) =
      cost i j f+cost i k f-cost j k f + if j=k then 2*cost i j f else 0 := by
  by_cases hk : j=k
  · subst k
    change 2*sq (diff i j f)=_
    rw [dot_sq,←cost_twice,cost_self,ite_eq_left rfl]
    ring
  rw [ite_eq_right hk,add_zero,two_mul]
  conv_lhs => rhs;rw [dotProduct_comm]
  rw [←diff_symmetric,←diff_symmetric,←dotProduct_add,diff_pair i j k hk,
    dotProduct_sub,dotProduct_add]
  rfl

#print axioms rotate_three
#print axioms alternating
#print axioms diff_pair
#print axioms diff_symmetric
#print axioms diff_inner
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def rowChange (f : State n) (i : Fin n) (a : Fin n → ℝ) : State n :=
  ∑ j, a j • diff i j f

theorem row_expand (f : State n) (i : Fin n) (a : Fin n → ℝ) :
    2*sq (rowChange f i a)=∑ j,∑ k,
      ((a j*cost i j f)*a k + a j*(a k*cost i k f) -
      (a j*a k)*cost j k f + if j=k then 2*(a j^2*cost i j f) else 0) := by
  simp only [sq,rowChange,sum_dotProduct,dotProduct_sum,mul_sum]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => ?_
  rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul]
  have h := diff_inner i j k f
  by_cases e : j=k
  · subst k
    rw [ite_eq_left rfl] at h ⊢
    linear_combination (a j*a j)*h
  · rw [ite_eq_right e] at h ⊢
    rw [dotProduct_comm (diff i k f)]
    linear_combination (a j*a k)*h

theorem row_square (f : State n) (i : Fin n) (a : Fin n → ℝ) :
    2*sq (rowChange f i a)=
       2*(∑ j,a j)*(∑ j,a j*cost i j f)
       - (∑ j,∑ k,(a j*a k)*cost j k f) + 2*(∑ j,a j^2*cost i j f) := by
  have h : (∑ j,∑ k,if j=k then 2*(a j^2*cost i j f) else 0)=
      2*(∑ j,a j^2*cost i j f) := by rw [mul_sum]; simp
  rw [row_expand]
  simp only [sum_add_distrib,sum_sub_distrib,h,←mul_sum,←sum_mul]
  ring

noncomputable def hadSquare (V : Weights n) : Weights n :=
    Matrix.of fun i j => (V i j)^2

theorem sum_gram (f : State n) (V : Weights n) :
   (∑ i,∑ j,∑ k,(V i j*V i k)*cost j k f)=weighted (Vᵀ*V) f := by
  rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  apply sum_congr rfl
  intro k _
  rw [←sum_mul,Matrix.mul_apply]
  rfl

theorem row_bound (f : State n) (V : Weights n) (r : ℝ) (h : ∀ i,∑ j,V i j=r) :
    0 ≤ 2*r*weighted V f-weighted (Vᵀ*V) f+2*weighted (hadSquare V) f := by
  have hp : 0≤∑ i,2*sq (rowChange f i (V i)) :=
    sum_nonneg fun i _ => mul_nonneg (by norm_num) (dot_pos _)
  simp only [row_square,h,sum_add_distrib,sum_sub_distrib,←mul_sum,sum_gram] at hp
  exact hp

#print axioms row_expand
#print axioms row_square
#print axioms sum_gram
#print axioms row_bound
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n t : ℕ}

noncomputable def siteMass (f : State n) (i : Fin n) := ∑ x,(up f x i)^2

theorem mass_sum {f : State n} (h : onLayer t f) :
    (∑ i,siteMass f i)=t*sq f := by
  unfold siteMass
  rw [sum_comm,←up_mass h]
  simp only [dot_sq]

theorem pair_upper (f : State n) (x : Bits n) (i j : Fin n) :
    pairTerm f x i j ≤ 2*((up f x i)^2+(up f x j)^2) := by
  by_cases h : i=j
  · subst j
    simp only [pairTerm,ite_true,sub_self,zero_pow (by decide : 2≠0)]
    nlinarith [sq_nonneg (up f x i)]
  have ho : 0≤occupied f x i * occupied f x j := by
    unfold occupied
    split_ifs <;> first | exact mul_self_nonneg _ | simp
  rw [pairTerm,ite_eq_right h]
  linarith only [ho,sq_nonneg (up f x i+up f x j)]

theorem cost_upper (f : State n) (i j : Fin n) :
    cost i j f≤2*(siteMass f i+siteMass f j) := by
  rw [pair_identity,siteMass,siteMass,←sum_add_distrib,mul_sum]
  exact sum_le_sum (fun x _ => pair_upper _ _ _ _)

structure Bistochastic (M : Weights n) : Prop where
  nn : ∀ i j,0≤M i j
  row : ∀ i,∑ j,M i j=1
  col : ∀ j,∑ i,M i j=1

theorem sum_both {M : Weights n} (h : Bistochastic M) (p : Fin n → ℝ) :
    (∑ i,∑ j,M i j*(2*(p i+p j))) = 4*(∑ i,p i) := by
  have e (i j) : M i j*(2*(p i+p j))=2*(p i*M i j)+2*(M i j*p j) := by ring
  simp only [e,sum_add_distrib,←mul_sum,h.row,mul_one]
  rw [sum_comm (f:=fun i j => M i j*p j)]
  simp only [←sum_mul,h.col,one_mul]
  ring

theorem stochastic_low {M : Weights n} (h : Bistochastic M)
    {f : State n} (hl : onLayer t f) : weighted M f≤4*t*sq f := by
  calc
    _ ≤ ∑ i,∑ j,M i j*(2*(siteMass f i+siteMass f j)) := by
      exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (cost_upper f i j) (h.nn i j)
    _ = _ := by rw [sum_both h,mass_sum hl,mul_assoc]

theorem stochastic_low_scale {M : Weights n} (h : Bistochastic M)
    {f : State n} (L : Lowest t f) :
    ((n:ℝ)+2)*weighted M f≤4*allCost f := by
  apply le_trans (mul_le_mul_of_nonneg_left (stochastic_low h L.supported) (by positivity))
  rw [complete_low L]
  have he : (2:ℝ)*t≤n := by exact_mod_cast L.small
  have hp : 0≤sq f := dot_pos _
  linarith only [mul_nonneg (mul_nonneg (Nat.cast_nonneg (α:=ℝ) t) hp) (sub_nonneg.mpr he)]

theorem stochastic_scale {M : Weights n} (h : Bistochastic M) (v : State n) :
    ((n:ℝ)+2)*weighted M v≤4*allCost v := by
  let A : Operator n := (4:ℝ) • totalOp n - ((n:ℝ)+2) • interaction M
  have ha : compatible A := ((total_compatible n).smul _).sub ((interaction_compatible M).smul _)
  have hs : Aᵀ=A := by simp only [A,transpose_sub,transpose_smul,total_symm,interaction_symm]
  have form (f : State n) :
      f ⬝ᵥ A *ᵥ f=4*allCost f-((n:ℝ)+2)*weighted M f := by
    simp only [A,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      total_form,weighted_form]
  rw [←sub_nonneg,←form]
  exact lowest_form ha hs (fun _ _ L => by
    rw [form,sub_nonneg]; exact stochastic_low_scale h L) v

#print axioms mass_sum
#print axioms pair_upper
#print axioms cost_upper
#print axioms sum_both
#print axioms stochastic_low
#print axioms stochastic_low_scale
#print axioms stochastic_scale
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def flat (n : ℕ) (a : ℝ) : Weights n := Matrix.of fun _ _ => a
noncomputable def uniform (n : ℕ) : Weights n := flat n (1/(n:ℝ))

theorem flat_form (a : ℝ) (f : State n) : weighted (flat n a) f=a*allCost f := by
  simp only [weighted,flat,of_apply,←mul_sum,allCost]

theorem uniform_form (f : State n) : weighted (uniform n) f=allCost f/n := by
  rw [uniform,flat_form]
  ring

theorem all_nonneg (f : State n) : 0≤allCost f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => cost_nonneg i j f

theorem uniform_nonneg (f : State n) : 0≤weighted (uniform n) f := by
  rw [uniform_form]
  exact div_nonneg (all_nonneg f) (by positivity)

theorem symm_at {W : Weights n} (h : Wᵀ=W) (i j : Fin n) : W i j=W j i :=
  congrFun (congrFun h j) i

structure Mirror (W : Weights n) : Prop where
  symm : Wᵀ=W
  orth : Wᵀ*W=1
  row : ∀ i,∑ j,W i j=1

theorem Mirror.col {W : Weights n} (h : Mirror W) (j : Fin n) : ∑ i,W i j=1 := by
  simp_rw [symm_at h.symm _ j]
  exact h.row j

theorem Mirror.squares {W : Weights n} (h : Mirror W) (j : Fin n) :
    ∑ i,(W i j)^2=1 := by
  have e := congrFun (congrFun h.orth j) j
  simpa [Matrix.mul_apply,pow_two] using e

theorem Mirror.bistochastic {W : Weights n} (h : Mirror W) :
    Bistochastic (hadSquare W) := by
  refine ⟨fun i j => sq_nonneg (W i j),?_,h.squares⟩
  intro i
  simp only [hadSquare,of_apply,symm_at h.symm i _,h.squares]

theorem Mirror.shifted {W : Weights n} (h : Mirror W) (c : ℝ) :
    (W-flat n c)ᵀ*(W-flat n c)=1-flat n (2*c-n*c^2) := by
  ext i j
  have g : (∑ k,W k i*W k j)=(1 : Weights n) i j := by
    simpa only [Matrix.mul_apply,transpose_apply] using congrFun (congrFun h.orth i) j
  simp only [Matrix.mul_apply,transpose_apply,Matrix.sub_apply,flat,of_apply,
    sub_mul,mul_sub,sum_sub_distrib,g,←mul_sum,←sum_mul,h.col,sum_const,card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  ring

theorem square_shift (W : Weights n) (f : State n) (c : ℝ) :
    weighted (hadSquare (W-flat n c)) f =
    weighted (hadSquare W) f-2*c*weighted W f+c^2*allCost f := by
  simp only [weighted,hadSquare,flat,of_apply,Matrix.sub_apply,allCost,
     mul_sum,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

#print axioms flat_form
#print axioms uniform_form
#print axioms all_nonneg
#print axioms uniform_nonneg
#print axioms symm_at
#print axioms Mirror.col
#print axioms Mirror.squares
#print axioms Mirror.bistochastic
#print axioms Mirror.shifted
#print axioms square_shift
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem shifted_nonneg {W : Weights n} (h : Mirror W) (f : State n) (c : ℝ) :
    0 ≤ (2-2*(n+2:ℝ)*c)*weighted W f +
          ((n:ℝ)+2)*c^2*allCost f+2*weighted (hadSquare W) f := by
  have row (i : Fin n) : ∑ j,(W-flat n c) i j=1-n*c := by
    simp only [Matrix.sub_apply,flat,of_apply,sum_sub_distrib,h.row,
      sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hp := row_bound f _ _ row
  rw [h.shifted,square_shift,weighted_sub,weighted_sub,weighted_one,flat_form,flat_form] at hp
  linarith only [hp]

theorem mirror_upper {W : Weights n} (h : Mirror W) (f : State n) :
    ((n:ℝ)+2)*weighted W f≤4*allCost f := by
  have hp : 0<(n:ℝ)+2 := by positivity
  have he := shifted_nonneg h f (4/(n+2))
  have e : (2:ℝ)-2*(n+2:ℝ)*(4/(n+2))=-6 := by field_simp; ring
  have ec : ((n:ℝ)+2)*(4/(n+2))^2=16/(n+2) := by field_simp; ring
  rw [e,ec] at he
  have hx := mul_nonneg hp.le he
  have ha : ((n:ℝ)+2)*(16/(n+2)*allCost f)=16*allCost f := by
    field_simp
  linarith only [hx,ha,stochastic_scale h.bistochastic f]

noncomputable def ratio (n : ℕ) : ℝ := (3*(n:ℝ)-2)/(n+2)

theorem mirror_centered (hn : 1≤n) {W : Weights n} (h : Mirror W) (f : State n) :
    weighted (W-uniform n) f≤ratio n*weighted (uniform n) f := by
  have hp : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [weighted_sub,uniform_form,ratio]
  apply le_of_mul_le_mul_left _ (show 0<(n:ℝ)+2 by positivity)
  have e : ((n:ℝ)+2)*((3*(n:ℝ)-2)/(n+2)*(allCost f/n))+
      ((n:ℝ)+2)*(allCost f/n)=4*allCost f := by field_simp;ring
  linarith only [e,mirror_upper h f]

theorem ratio_bounds (hn : 1≤n) :
    0≤ratio n ∧ ratio n<3 := by
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  unfold ratio
  constructor
  · exact div_nonneg (by linarith) (by positivity)
  · rw [div_lt_iff₀ (by positivity)]
    linarith

#print axioms shifted_nonneg
#print axioms mirror_upper
#print axioms mirror_centered
#print axioms ratio_bounds
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def centerOp (n : ℕ) : Weights n := 1-uniform n
noncomputable def costs (f : State n) : Weights n := Matrix.of fun i j => cost i j f
noncomputable def compressed (f : State n) : Weights n :=
  centerOp n * costs f * centerOp n

theorem costs_symm (f : State n) : (costs f)ᵀ=costs f := by
  ext i j
  exact cost_reverse j i f

theorem costs_trace (M : Weights n) (f : State n) :
    (M*costs f).trace=weighted M f := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply,costs,of_apply,weighted]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [cost_reverse j i]

theorem uniform_symm (n : ℕ) : (uniform n)ᵀ=uniform n := by ext; rfl

theorem uniform_row (hn : 1≤n) (i : Fin n) : ∑ j, uniform n i j=1 := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  simp only [uniform,flat,of_apply,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem center_symm (n : ℕ) : (centerOp n)ᵀ=centerOp n := by
  rw [centerOp,transpose_sub,transpose_one,uniform_symm]

theorem center_one (hn : 1≤n) : centerOp n *ᵥ (1 : Fin n → ℝ)=0 := by
  rw [centerOp,sub_mulVec,one_mulVec]
  funext i
  simp [mulVec,dotProduct,uniform_row hn]

theorem constant_right {D : Weights n} {a : ℝ} (hr : ∀ i,∑ j,D i j=a) :
    D*uniform n=a • uniform n := by
  ext i j
  simp only [Matrix.mul_apply,uniform,flat,of_apply,←sum_mul,hr,Matrix.smul_apply,smul_eq_mul]

theorem constant_left {D : Weights n} {a : ℝ} (hs : Dᵀ=D) (hr : ∀ i,∑ j,D i j=a) :
    uniform n*D=a • uniform n := by
  have hx := congrArg Matrix.transpose (constant_right hr)
  rwa [transpose_mul,transpose_smul,hs,uniform_symm] at hx

theorem uniform_sq (hn : 1≤n) : uniform n * uniform n=uniform n := by
  rw [constant_right (uniform_row hn),one_smul]

theorem compressed_symm (f : State n) : (compressed f)ᵀ=compressed f := by
  rw [compressed,transpose_mul,transpose_mul,center_symm,costs_symm,Matrix.mul_assoc]

theorem compressed_zero (hn : 1≤n) (f : State n) : compressed f *ᵥ (1 : Fin n → ℝ)=0 := by
  rw [compressed,←mulVec_mulVec,center_one hn,mulVec_zero]

theorem trace_centered (A : Weights n) (f : State n) :
    (A*compressed f).trace=weighted (centerOp n*A*centerOp n) f := by
  rw [compressed,←Matrix.mul_assoc,trace_mul_comm,←costs_trace]
  simp only [Matrix.mul_assoc]

theorem centered_equality {D : Weights n} (hs : Dᵀ=D) (hr : ∀ i,∑ j,D i j=0) :
    centerOp n*D*centerOp n=D := by
  rw [centerOp,sub_mul,Matrix.one_mul,constant_left hs hr,zero_smul,sub_zero,mul_sub,
    Matrix.mul_one,constant_right hr,zero_smul,sub_zero]

theorem centered_mirror (hn : 1≤n) {W : Weights n} (h : Mirror W) :
    centerOp n*W*centerOp n=W-uniform n := by
  rw [centerOp,sub_mul,Matrix.one_mul,constant_left h.symm h.row,one_smul,mul_sub,
    Matrix.mul_one,sub_mul,constant_right h.row,one_smul,uniform_sq hn,sub_self,sub_zero]

#print axioms costs_symm
#print axioms costs_trace
#print axioms uniform_symm
#print axioms uniform_row
#print axioms center_symm
#print axioms center_one
#print axioms constant_right
#print axioms constant_left
#print axioms uniform_sq
#print axioms compressed_symm
#print axioms compressed_zero
#print axioms trace_centered
#print axioms centered_equality
#print axioms centered_mirror
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem orthogonal_diagonal {A : Weights n} (hs : Aᵀ=A) :
    ∃ (U : Weights n) (d : Fin n → ℝ), Uᵀ*U=1 ∧ U*Uᵀ=1 ∧ A=U*diagonal d*Uᵀ := by
  have hh : A.IsHermitian := isHermitian_iff_isSymm.mpr hs
  let U : Weights n := hh.eigenvectorUnitary
  have e : star U=Uᵀ := by rw [star_eq_conjTranspose,conjTranspose_eq_transpose_of_trivial]
  refine ⟨U,hh.eigenvalues,?_,?_,?_⟩
  · rw [←e]; exact hh.eigenvectorUnitary.property.1
  · rw [←e]; exact hh.eigenvectorUnitary.property.2
  · rw [←e]
    simpa only [Unitary.conjStarAlgAut_apply,RCLike.ofReal_real_eq_id,Function.id_comp] using
      hh.spectral_theorem

noncomputable def chooseSign (a : ℝ) : ℝ := if 0≤a then 1 else -1
noncomputable def signs (U : Weights n) (d : Fin n → ℝ) : Weights n :=
  U*diagonal (chooseSign ∘ d)*Uᵀ

theorem sign_times (a : ℝ) : chooseSign a * a=|a| := by
  unfold chooseSign
  split
  · rename_i h; simp [abs_of_nonneg h]
  · rename_i h; simp [abs_of_neg (lt_of_not_ge h)]

theorem sign_squared (a : ℝ) : chooseSign a * chooseSign a=1 := by
  unfold chooseSign
  split <;> simp

theorem sign_symm (U : Weights n) (d : Fin n → ℝ) : (signs U d)ᵀ=signs U d := by
  rw [signs,transpose_mul,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem sign_action {U : Weights n} (hl : Uᵀ*U=1) (d : Fin n → ℝ) :
    signs U d*U=U*diagonal (chooseSign ∘ d) := by
  rw [signs,Matrix.mul_assoc,hl,Matrix.mul_one]

theorem sign_orthogonal {U : Weights n} (hl : Uᵀ*U=1) (hr : U*Uᵀ=1)
    (d : Fin n → ℝ) : (signs U d)ᵀ*signs U d=1 := by
  have h : diagonal (chooseSign ∘ d)*diagonal (chooseSign ∘ d)=(1 : Weights n) := by
    rw [diagonal_mul_diagonal]
    simp only [Function.comp_apply,sign_squared,diagonal_one]
  rw [sign_symm]
  conv_lhs => rhs;rw [signs]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,sign_action hl,Matrix.mul_assoc U,h,Matrix.mul_one,hr]

theorem sign_fix {U : Weights n} (hl : Uᵀ*U=1) (hr : U*Uᵀ=1)
    (d v : Fin n → ℝ) (hv : (U*diagonal d*Uᵀ) *ᵥ v=0) : signs U d *ᵥ v=v := by
  have hz := congrArg (Uᵀ *ᵥ ·) hv
  rw [mulVec_mulVec,mulVec_zero,←Matrix.mul_assoc,←Matrix.mul_assoc,hl,Matrix.one_mul,
    ←mulVec_mulVec] at hz
  have hg : diagonal (chooseSign ∘ d) *ᵥ (Uᵀ *ᵥ v)=Uᵀ *ᵥ v := by
    funext i
    have he := congrFun hz i
    rw [mulVec_diagonal,Pi.zero_apply] at he
    rw [mulVec_diagonal,Function.comp_apply]
    rcases mul_eq_zero.mp he with h|h
    · simp [h,chooseSign]
    · rw [h,mul_zero]
  rw [signs,←mulVec_mulVec,←mulVec_mulVec,hg,mulVec_mulVec,hr,one_mulVec]

theorem sign_mirror {U : Weights n} (hl : Uᵀ*U=1) (hr : U*Uᵀ=1)
    (d : Fin n → ℝ) (hv : (U*diagonal d*Uᵀ) *ᵥ (1 : Fin n → ℝ)=0) :
    Mirror (signs U d) := by
  refine ⟨sign_symm _ _,sign_orthogonal hl hr d,fun i => ?_⟩
  simpa [mulVec,dotProduct] using congrFun (sign_fix hl hr d 1 hv) i

#print axioms orthogonal_diagonal
#print axioms sign_times
#print axioms sign_squared
#print axioms sign_symm
#print axioms sign_action
#print axioms sign_orthogonal
#print axioms sign_fix
#print axioms sign_mirror
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

def formBound (D : Weights n) (r : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, |v ⬝ᵥ D *ᵥ v| ≤ r*sq v

theorem trace_rotated (D U : Weights n) (d : Fin n → ℝ) :
    (D*(U*diagonal d*Uᵀ)).trace = ∑ i,(Uᵀ*D*U) i i*d i := by
  rw [←Matrix.mul_assoc,trace_mul_comm,←Matrix.mul_assoc,←Matrix.mul_assoc]
  simp only [Matrix.trace,diag_apply,mul_diagonal]

theorem sign_trace {U : Weights n} (hl : Uᵀ*U=1) (d : Fin n → ℝ) :
    (signs U d*(U*diagonal d*Uᵀ)).trace=∑ i,|d i| := by
  rw [trace_rotated,Matrix.mul_assoc,sign_action hl,←Matrix.mul_assoc,hl,Matrix.one_mul]
  simp only [diagonal_apply_eq,Function.comp_apply,sign_times]

theorem rotated_entry (D U : Weights n) (i : Fin n) :
    (Uᵀ*D*U) i i=U.col i ⬝ᵥ D *ᵥ U.col i := by
  rw [Matrix.mul_assoc,Matrix.mul_apply]
  rfl

theorem orthogonal_unit {U : Weights n} (hl : Uᵀ*U=1) (i : Fin n) :
    sq (U.col i)=1 := by
  have h := rotated_entry (1 : Weights n) U i
  rw [Matrix.mul_one,hl,Matrix.one_apply,ite_eq_left rfl,one_mulVec] at h
  exact h.symm

theorem trace_bound {D U : Weights n} {r : ℝ} (hl : Uᵀ*U=1) (d : Fin n → ℝ)
    (hd : formBound D r) :
    |(D*(U*diagonal d*Uᵀ)).trace| ≤ r*(signs U d*(U*diagonal d*Uᵀ)).trace := by
  rw [trace_rotated,sign_trace hl,mul_sum]
  apply le_trans (abs_sum_le_sum_abs _ _)
  apply sum_le_sum
  intro i _
  rw [abs_mul,rotated_entry]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa only [orthogonal_unit hl,mul_one] using hd (U.col i)

theorem signed_control (hn : 1≤n) {D : Weights n} {r : ℝ}
    (hs : Dᵀ=D) (hr : ∀ i,∑ j,D i j=0) (hp : 0≤r)
    (hd : formBound D r) (f : State n) :
    |weighted D f| ≤ ratio n*r*weighted (uniform n) f := by
  obtain ⟨U,d,hl,hu,hc⟩ := orthogonal_diagonal (compressed_symm f)
  have hz := compressed_zero hn f
  rw [hc] at hz
  have hm := sign_mirror hl hu d hz
  have hb := trace_bound hl d hd
  rw [←hc,trace_centered,centered_equality hs hr,trace_centered,centered_mirror hn hm] at hb
  apply hb.trans
  rw [mul_comm (ratio n),mul_assoc]
  exact mul_le_mul_of_nonneg_left (mirror_centered hn hm f) hp

#print axioms trace_rotated
#print axioms sign_trace
#print axioms rotated_entry
#print axioms orthogonal_unit
#print axioms trace_bound
#print axioms signed_control
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

def sizeBound (D : Weights n) (r : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, sq (D *ᵥ v) ≤ r^2 * sq v

theorem size_to_form {D : Weights n} {r : ℝ} (hp : 0≤r) (hd : sizeBound D r) :
    formBound D r := by
  intro v
  have e : (v ⬝ᵥ D *ᵥ v)^2 ≤ sq v*sq (D *ᵥ v) := by
    rw [dot_sq,dot_sq]
    exact sum_mul_sq_le_sq_mul_sq univ v (D *ᵥ v)
  have he : |v ⬝ᵥ D *ᵥ v|^2 ≤ (r*sq v)^2 := by
    rw [sq_abs]
    apply le_trans e
    calc
      _ ≤ sq v*(r^2*sq v) := mul_le_mul_of_nonneg_left (hd v) (dot_pos _)
      _ = _ := by ring
  exact le_of_sq_le_sq he (mul_nonneg hp (dot_pos v))

theorem center_sq (hn : 1≤n) : centerOp n*centerOp n=centerOp n := by
  unfold centerOp
  rw [mul_sub,Matrix.mul_one,sub_mul,Matrix.one_mul,uniform_sq hn,sub_self,sub_zero]

theorem proj_form {A : Weights n} (hs : Aᵀ=A) (he : A*A=A) (v : Fin n → ℝ) :
    v ⬝ᵥ A *ᵥ v=sq (A *ᵥ v) := by
  rw [sq,←symmetry_dot _ hs v (A *ᵥ v),mulVec_mulVec,he]

theorem center_contractive (hn : 1≤n) (v : Fin n → ℝ) :
    sq (centerOp n *ᵥ v)≤sq v := by
  rw [←proj_form (center_symm _) (center_sq hn),centerOp,sub_mulVec,one_mulVec,
    dotProduct_sub,proj_form (uniform_symm _) (uniform_sq hn)]
  exact sub_le_self _ (dot_pos _)

theorem sandwich (A : Weights n) (v : Fin n → ℝ) :
    v ⬝ᵥ (centerOp n*A*centerOp n) *ᵥ v =
    centerOp n *ᵥ v ⬝ᵥ A *ᵥ (centerOp n *ᵥ v) := by
  rw [←mulVec_mulVec,←mulVec_mulVec,symmetry_dot _ (center_symm n)]

theorem shifted_rows (hn : 1≤n) {M : Weights n} (hr : ∀ i,∑ j,M i j=1)
    (i : Fin n) : ∑ j,(M-uniform n) i j=0 := by
  simp only [Matrix.sub_apply,sum_sub_distrib,hr,uniform_row hn,sub_self]

theorem shifted_symm {M : Weights n} (hs : Mᵀ=M) :
    (M-uniform n)ᵀ=M-uniform n := by rw [transpose_sub,hs,uniform_symm]

theorem projected_shift (hn : 1≤n) {M : Weights n} (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1) :
    centerOp n*M*centerOp n=M-uniform n := by
  rw [centerOp,sub_mul,Matrix.one_mul,constant_left hs hr,one_smul,mul_sub,
    Matrix.mul_one,sub_mul,constant_right hr,one_smul,uniform_sq hn,sub_self,sub_zero]

theorem centered_psd (hn : 1≤n) {M : Weights n} (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1)
    (hM : M.PosSemidef) (v : Fin n → ℝ) :
    0≤v ⬝ᵥ (M-uniform n) *ᵥ v := by
  rw [←projected_shift hn hs hr,sandwich]
  simpa using hM.dotProduct_mulVec_nonneg (centerOp n *ᵥ v)

#print axioms size_to_form
#print axioms center_sq
#print axioms proj_form
#print axioms center_contractive
#print axioms sandwich
#print axioms shifted_rows
#print axioms shifted_symm
#print axioms projected_shift
#print axioms centered_psd
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

def band (D : Weights n) (a b : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, |v ⬝ᵥ D *ᵥ v-a*sq (centerOp n *ᵥ v)| ≤ b*sq v

theorem centered_row (hn : 1≤n) (i : Fin n) : ∑ j,centerOp n i j=0 := by
  simp [centerOp,Matrix.sub_apply,sum_sub_distrib,uniform_row hn,Matrix.one_apply]

theorem band_form (hn : 1≤n) {D : Weights n} {a b : ℝ} (hb : band D a b) :
    formBound (D-a • centerOp n) b := by
  intro v
  rw [sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
    proj_form (center_symm n) (center_sq hn)]
  exact hb v

theorem size_band {D : Weights n} {r : ℝ} (hp : 0≤r) (hd : sizeBound D r) :
    band D 0 r := by
  intro v
  rw [zero_mul,sub_zero]
  exact size_to_form hp hd v

theorem interval_band (hn : 1≤n) {D : Weights n} {l u : ℝ} (hlu : l≤u)
    (hs : Dᵀ=D) (hr : ∀ i,∑ j,D i j=0)
    (he : ∀ v : Fin n → ℝ, l*sq v≤v ⬝ᵥ D *ᵥ v ∧ v ⬝ᵥ D *ᵥ v≤u*sq v) :
    band D ((l+u)/2) ((u-l)/2) := by
  intro v
  obtain ⟨hl',hu'⟩ := he (centerOp n *ᵥ v)
  rw [←sandwich,centered_equality hs hr] at hl' hu'
  apply le_trans _ (mul_le_mul_of_nonneg_left (center_contractive hn v)
    (show 0≤(u-l)/2 by linarith only [hlu]))
  rw [abs_le]
  constructor <;> linarith only [hl',hu']

theorem psd_band (hn : 1≤n) {M : Weights n} {r : ℝ} (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1)
    (hp : 0≤r) (hd : sizeBound (M-uniform n) r) (hM : M.PosSemidef) :
    band (M-uniform n) (r/2) (r/2) := by
  have he (v : Fin n → ℝ) :
      0*sq v≤v ⬝ᵥ (M-uniform n) *ᵥ v ∧ v ⬝ᵥ (M-uniform n) *ᵥ v≤r*sq v := by
    rw [zero_mul]
    exact ⟨centered_psd hn hs hr hM v,(le_abs_self _).trans (size_to_form hp hd v)⟩
  simpa only [zero_add,sub_zero] using
    interval_band hn hp (shifted_symm hs) (shifted_rows hn hr) he

theorem offset_control (hn : 1≤n) {D : Weights n} {a b : ℝ}
    (hs : Dᵀ=D) (hr : ∀ i,∑ j,D i j=0) (hp : 0≤b)
    (hd : band D a b) (f : State n) :
    |weighted D f+a*weighted (uniform n) f| ≤ ratio n*b*weighted (uniform n) f := by
  have hs' : (D-a • centerOp n)ᵀ=D-a • centerOp n := by
    rw [transpose_sub,transpose_smul,hs,center_symm]
  have hr' (i : Fin n) : ∑ j,(D-a • centerOp n) i j=0 := by
    simp only [Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul,sum_sub_distrib,
      hr,←mul_sum,centered_row hn,mul_zero,sub_zero]
  have hx := signed_control hn hs' hr' hp (band_form hn hd) f
  rwa [weighted_sub,weighted_smul,centerOp,weighted_sub,weighted_one,zero_sub,
    mul_neg,sub_neg_eq_add] at hx

#print axioms centered_row
#print axioms band_form
#print axioms size_band
#print axioms interval_band
#print axioms psd_band
#print axioms offset_control
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def X (M : Weights n) : Matrix (Bits n) (Bits n) ℂ :=
  ((1/(n:ℝ) : ℝ) : ℂ) • (∑ i,∑ j,(M i j : ℂ) • (1-exchange i j))

theorem x_as_real (M : Weights n) : X M = cx ((1/(n:ℝ)) • interaction M) := by
  rw [cx_smul,interaction_cx,X]

theorem x_energy (M : Weights n) (w : Wave n) : energy (X M) w=
    (1/(n:ℝ))*(weighted M (realPart w)+weighted M (imagPart w)) := by
  rw [x_as_real,cx_energy]
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,weighted_form,mul_add]

theorem energy_sub {α : Type} [Fintype α] (A B : Matrix α α ℂ) (w : α → ℂ) :
    energy (A-B) w=energy A w-energy B w := by
  rw [energy,energy,energy,sub_mulVec,dotProduct_sub,Complex.sub_re]

theorem x_sub_energy (M N : Weights n) (w : Wave n) :
    energy (X M-X N) w=energy (X (M-N)) w := by
  rw [energy_sub,x_energy,x_energy,x_energy,weighted_sub,weighted_sub]
  ring

theorem x_positive (w : Wave n) : 0≤energy (X (uniform n)) w := by
  rw [x_energy]
  exact mul_nonneg (by positivity) (add_nonneg (uniform_nonneg _) (uniform_nonneg _))

theorem x_band (hn : 1≤n) {M : Weights n} {a b : ℝ}
    (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1) (hp : 0≤b)
    (hd : band (M-uniform n) a b) (w : Wave n) :
    |energy (X M-X (uniform n)) w+a*energy (X (uniform n)) w| ≤
      ratio n*b*energy (X (uniform n)) w := by
  let D := M-uniform n
  let y (f : State n) := weighted D f+a*weighted (uniform n) f
  have h (f : State n) : |y f| ≤ ratio n*b*weighted (uniform n) f :=
    offset_control hn (shifted_symm hs) (shifted_rows hn hr) hp hd f
  have e : energy (X M-X (uniform n)) w+a*energy (X (uniform n)) w =
      (1/(n:ℝ))*(y (realPart w)+y (imagPart w)) := by
    rw [x_sub_energy,x_energy,x_energy]
    unfold y D
    ring
  rw [e,abs_mul,abs_of_nonneg (show 0≤(1/(n:ℝ)) by positivity),x_energy,
    mul_left_comm (ratio n*b)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [mul_add]
  exact (abs_add_le _ _).trans (add_le_add (h _) (h _))

theorem x_signed (hn : 1≤n) {M : Weights n} {r : ℝ}
    (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1) (hp : 0≤r)
    (hd : sizeBound (M-uniform n) r) (w : Wave n) :
    |energy (X M-X (uniform n)) w| ≤ ratio n*r*energy (X (uniform n)) w := by
  simpa only [zero_mul,add_zero] using x_band hn hs hr hp (size_band hp hd) w

#print axioms x_as_real
#print axioms x_energy
#print axioms energy_sub
#print axioms x_sub_energy
#print axioms x_positive
#print axioms x_band
#print axioms x_signed
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem x_psd (hn : 1≤n) {M : Weights n} {r : ℝ}
    (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1) (hp : 0≤r)
    (hd : sizeBound (M-uniform n) r) (hM : M.PosSemidef) (w : Wave n) :
    -((ratio n+1)/2*r)*energy (X (uniform n)) w ≤ energy (X M-X (uniform n)) w ∧
     energy (X M-X (uniform n)) w ≤ (ratio n-1)/2*r*energy (X (uniform n)) w := by
  have he := abs_le.mp (x_band hn hs hr (div_nonneg hp (by norm_num : (0:ℝ)≤2)) (psd_band hn hs hr hp hd hM) w)
  constructor <;> linarith only [he.1,he.2]

theorem improved_signed (hn : 1≤n) {M : Weights n} {r : ℝ}
    (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1) (hp : 0≤r)
    (hd : sizeBound (M-uniform n) r) (w : Wave n) :
    |energy (X M-X (uniform n)) w| ≤ 3*r*energy (X (uniform n)) w :=
  (x_signed hn hs hr hp hd w).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (ratio_bounds hn).2.le hp)
      (x_positive w))

theorem improved_psd (hn : 1≤n) {M : Weights n} {r : ℝ}
    (hs : Mᵀ=M) (hr : ∀ i,∑ j,M i j=1) (hp : 0≤r)
    (hd : sizeBound (M-uniform n) r) (hM : M.PosSemidef) (w : Wave n) :
    -(2*r)*energy (X (uniform n)) w ≤ energy (X M-X (uniform n)) w ∧
     energy (X M-X (uniform n)) w ≤ r*energy (X (uniform n)) w := by
  have he := x_psd hn hs hr hp hd hM w
  have hx := mul_le_mul_of_nonneg_right (ratio_bounds hn).2.le (mul_nonneg hp (x_positive w))
  constructor <;> linarith only [he.1,he.2,hx]

/-- With X normalized by 1/n, the two pairs of constants on C50 page 269.
Nonnegativity of entries may be omitted from the stronger results. -/
theorem exchange_175 (n : ℕ) (M : Weights n) (r : ℝ) (hn : 1≤n)
    (hs : Mᵀ=M) (_hnn : ∀ i j,0≤M i j) (hr : ∀ i,∑ j,M i j=1) (hp : 0≤r)
    (hd : ∀ v : Fin n → ℝ,(M-uniform n) *ᵥ v ⬝ᵥ (M-uniform n) *ᵥ v ≤ r^2*(v ⬝ᵥ v)) :
    (∀ w : Wave n, -(5*r)*energy (X (uniform n)) w ≤ energy (X M-X (uniform n)) w ∧
      energy (X M-X (uniform n)) w ≤ 5*r*energy (X (uniform n)) w) ∧
    (M.PosSemidef → ∀ w : Wave n,
      -(3*r)*energy (X (uniform n)) w ≤ energy (X M-X (uniform n)) w ∧
      energy (X M-X (uniform n)) w ≤ 2*r*energy (X (uniform n)) w) := by
  constructor
  · intro w
    have hb := abs_le.mp (improved_signed hn hs hr hp hd w)
    constructor <;> linarith only [hb.1,hb.2,mul_nonneg hp (x_positive w)]
  · intro hM w
    have hb := improved_psd hn hs hr hp hd hM w
    constructor <;> linarith only [hb.1,hb.2,mul_nonneg hp (x_positive w)]

#print axioms x_psd
#print axioms improved_signed
#print axioms improved_psd
#print axioms exchange_175
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem same_diff (i j : Fin n) (f : State n) : diff i j f=diff j i f := by
  funext x
  simp only [diff,Equiv.swap_comm i j]

theorem zero_diff (i : Fin n) (f : State n) : diff i i f=0 := by
  funext x
  simp [diff]

theorem repeat_diff (i j : Fin n) (f : State n) :
    diff i j (diff i j f)=(2:ℝ) • diff i j f := by
  funext x
  rw [diff,diff_flip,Pi.smul_apply,smul_eq_mul]
  ring

theorem commute_diff (i j k l : Fin n) (h : [i,j,k,l].Nodup) (f : State n) :
    diff i j (diff k l f)=diff k l (diff i j f) := by
  have he := (Equiv.Perm.disjoint_swap_swap h).commute.eq
  funext x
  have e : (x ∘ Equiv.swap i j) ∘ Equiv.swap k l = (x ∘ Equiv.swap k l) ∘ Equiv.swap i j :=
    congrArg (fun p : SitePerm n => x ∘ p) he
  simp only [diff,e]
  ring

noncomputable def joint (f : State n) (i j k l : Fin n) : ℝ :=
  if [i,j,k,l].Nodup then diff i j f ⬝ᵥ diff k l f else 0

theorem joint_cost (f : State n) (i j k l : Fin n) (h : [i,j,k,l].Nodup) :
    2*joint f i j k l=cost i j (diff k l f) := by
  have e : cost i j (diff k l f)=diff k l f ⬝ᵥ diff i j (diff k l f) := rfl
  rw [joint,ite_eq_left h,e,commute_diff i j k l h,diff_symmetric k l (diff k l f),
    repeat_diff,smul_dotProduct,smul_eq_mul,dotProduct_comm]

theorem joint_pos (f : State n) (i j k l : Fin n) : 0≤joint f i j k l := by
  by_cases h : [i,j,k,l].Nodup
  · linarith only [joint_cost f _ _ _ _ h,cost_nonneg i j (diff k l f)]
  simp [joint,h]

theorem joint_turn (f : State n) (i j k l : Fin n) : joint f i j k l=joint f k l i j := by
  have h : [i,j,k,l].Nodup ↔ [k,l,i,j].Nodup := by simp; grind
  simp only [joint,h,dotProduct_comm (diff i j f)]

theorem joint_distance (f : State n) (i j k l : Fin n) (hi : i≠k) (hj : i≠l)
    (hjk : j≠k) (hjl : j≠l) (hkl : k≠l) :
    2*joint f i j k l=cost i j (diff k l f) := by
  by_cases e : i=j
  · subst j
    simp [joint,cost_self]
  exact joint_cost f _ _ _ _ (by simp [hi,hj,hjk,hjl,hkl,e])

#print axioms same_diff
#print axioms zero_diff
#print axioms repeat_diff
#print axioms commute_diff
#print axioms joint_cost
#print axioms joint_pos
#print axioms joint_turn
#print axioms joint_distance
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem joint_route (f : State n) (o i j k l : Fin n) (h : [i,j,k,l].Nodup)
    (hok : o≠k) (hol : o≠l) :
    joint f i j k l ≤ 2*(joint f i o k l+joint f o j k l) := by
  have hi : i≠k ∧ i≠l ∧ j≠k ∧ j≠l ∧ k≠l := by simp at h;grind
  obtain ⟨hik,hil,hjk,hjl,hkl⟩ := hi
  have e := joint_cost f i j k l h
  have a := joint_distance f i o k l hik hil hok hol hkl
  have b := joint_distance f o j k l hok hol hjk hjl hkl
  have c := path_two (diff k l f) i j o 1 1 (by norm_num) (by norm_num)
  linarith only [e,a,b,c]

theorem joint_charge (f : State n) (o i j k l : Fin n) :
    joint f i j k l ≤ joint f o j k l+joint f i o k l+joint f i j o l+joint f i j k o := by
  have h1 := joint_pos f o j k l
  have h2 := joint_pos f i o k l
  have h3 := joint_pos f i j o l
  have h4 := joint_pos f i j k o
  by_cases h : [i,j,k,l].Nodup
  swap
  · rw [joint,ite_eq_right h]
    linarith only [h1,h2,h3,h4]
  by_cases hi : o=i
  · subst o; linarith
  by_cases hj : o=j
  · subst o; linarith
  by_cases hk : o=k
  · subst o; linarith
  by_cases hl : o=l
  · subst o; linarith
  have h' : [k,l,i,j].Nodup := by simp at h ⊢; grind
  have h5 := joint_route f o i j k l h hk hl
  have h6 := joint_route f o k l i j h' hi hj
  rw [joint_turn f k l i j,joint_turn f k o i j,joint_turn f o l i j] at h6
  linarith only [h5,h6]

noncomputable def atSite (o : Fin n) (s : ℝ) (i : Fin n) := if i=o then s else 0

theorem product_correction (f : State n) (p : Fin n → ℝ) (s : ℝ) (o i j k l : Fin n) :
    (p i-atSite o s i)*(p j-atSite o s j)*(p k-atSite o s k)*(p l-atSite o s l)*joint f i j k l =
    p i*p j*p k*p l*joint f i j k l
     - (atSite o s i*p j*p k*p l*joint f i j k l
       +p i*atSite o s j*p k*p l*joint f i j k l
       +p i*p j*atSite o s k*p l*joint f i j k l
       +p i*p j*p k*atSite o s l*joint f i j k l) := by
  by_cases h : [i,j,k,l].Nodup
  swap
  · simp only [joint,h,ite_false,mul_zero,add_zero,sub_zero]
  simp at h
  unfold atSite
  split_ifs <;> first | ring1 | grind

#print axioms joint_route
#print axioms joint_charge
#print axioms product_correction
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}
abbrev Four (n : ℕ) := Fin n → Fin n → Fin n → Fin n → ℝ

noncomputable def eval4 (T : Four n) (a b c d : Fin n → ℝ) :=
   ∑ i,a i*(∑ j,b j*(∑ k,c k*(∑ l,d l*T i j k l)))

noncomputable def balance (p : Fin n → ℝ) (o : Fin n) := p-atSite o (∑ i,p i)

theorem sum_balance (p : Fin n → ℝ) (o : Fin n) : (∑ i,balance p o i)=0 := by
  simp [balance,atSite,sum_sub_distrib]

theorem move_weight (p : Fin n → ℝ) (o : Fin n) (g : Fin n → ℝ) :
    (∑ i,atSite o (∑ j,p j) i*g i)=∑ i,p i*g o := by
  simp [atSite,ite_mul,←sum_mul]

theorem eval_balance (f : State n) (p : Fin n → ℝ) (o : Fin n) :
    let c := balance p o
    let a := atSite o (∑ i,p i)
    let T := joint f
    eval4 T c c c c =
    eval4 T p p p p-(eval4 T a p p p+eval4 T p a p p+eval4 T p p a p+eval4 T p p p a) := by
  dsimp only
  simp only [eval4,balance,Pi.sub_apply,mul_sum,←sum_add_distrib,←sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  simpa only [mul_assoc] using product_correction f p (∑ i,p i) o i j k l

theorem charged_nonpositive (f : State n) (p : Fin n → ℝ) (hp : ∀ i,0≤p i) (o : Fin n) :
    let c := balance p o
    eval4 (joint f) c c c c ≤ 0 := by
  dsimp only
  rw [eval_balance,sub_nonpos]
  simp only [eval4,move_weight p o]
  simp only [mul_sum,←sum_add_distrib]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ =>
    sum_le_sum fun k _ => sum_le_sum fun l _ => ?_
  simp only [←mul_add]
  exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (joint_charge f o i j k l) (hp l)) (hp k)) (hp j)) (hp i)

#print axioms sum_balance
#print axioms move_weight
#print axioms eval_balance
#print axioms charged_nonpositive
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def rawPair (f : State n) : Four n :=
  fun i j k l => diff i j f ⬝ᵥ diff k l f

def touch (T : Four n) : Four n := fun i j k l => if i=k then T i j k l else 0
def twice (T : Four n) : Four n := fun i j k l => if i=k ∧ j=l then T i j k l else 0
def flipLeft (T : Four n) : Four n := fun i j k l => T j i k l
def flipRight (T : Four n) : Four n := fun i j k l => T i j l k

theorem cut_four (f : State n) :
    let T := rawPair f
    joint f=T-(touch T+flipLeft (touch T)+flipRight (touch T)+flipLeft (flipRight (touch T)))+
      (twice T+flipRight (twice T)) := by
  dsimp only
  funext i j k l
  simp only [Pi.add_apply,Pi.sub_apply,flipLeft,flipRight,twice,touch,rawPair,joint,
    same_diff j i f,same_diff l k f]
  by_cases hi : i=j
  · subst j; simp [zero_diff]
  by_cases hk : k=l
  · subst l; simp [zero_diff]
  simp only [List.nodup_cons,List.not_mem_nil,List.mem_cons,List.nodup_nil]
  split_ifs <;> first | ring1 | grind

noncomputable def poly (c : Fin n → ℝ) (T : Four n) := eval4 T c c c c

theorem poly_flip_left (c : Fin n → ℝ) (T : Four n) :
    poly c (flipLeft T)=poly c T := by
  simp only [poly,eval4,flipLeft,mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
    sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

theorem poly_flip_right (c : Fin n → ℝ) (T : Four n) :
    poly c (flipRight T)=poly c T := by
  simp only [poly,eval4,flipRight,mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

theorem poly_add (c : Fin n → ℝ) (T U : Four n) : poly c (T+U)=poly c T+poly c U := by
  simp only [poly,eval4,Pi.add_apply,mul_add,sum_add_distrib]

theorem poly_sub (c : Fin n → ℝ) (T U : Four n) : poly c (T-U)=poly c T-poly c U := by
  simp only [poly,eval4,Pi.sub_apply,mul_sub,sum_sub_distrib]

theorem poly_cut (f : State n) (c : Fin n → ℝ) :
    poly c (joint f)=poly c (rawPair f)-4*poly c (touch (rawPair f))+2*poly c (twice (rawPair f)) := by
  rw [cut_four]
  simp only [poly_add,poly_sub,poly_flip_left,poly_flip_right]
  ring

#print axioms cut_four
#print axioms poly_flip_left
#print axioms poly_flip_right
#print axioms poly_add
#print axioms poly_sub
#print axioms poly_cut
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def rowTotal (f : State n) (c : Fin n → ℝ) :=
    ∑ i,c i • rowChange f i c

noncomputable def pairAverage (f : State n) (c : Fin n → ℝ) :=
    ∑ i,∑ j,(c i*c j)*cost i j f

theorem poly_group (T : Four n) (c : Fin n → ℝ) :
    poly c T=∑ i,∑ k, c i*c k*(∑ j,∑ l,c j*c l*T i j k l) := by
  simp only [poly,eval4,mul_sum,mul_assoc]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  refine sum_congr rfl fun k _ => sum_congr rfl fun j _ => sum_congr rfl fun l _ => ?_
  ring

theorem rows_product (f : State n) (c : Fin n → ℝ) (i k : Fin n) :
    (∑ j,∑ l,c j*c l*rawPair f i j k l) = rowChange f i c ⬝ᵥ rowChange f k c := by
  unfold rowChange
  rw [sum_dotProduct]
  apply sum_congr rfl
  intro j _
  rw [dotProduct_sum]
  apply sum_congr rfl
  intro l _
  simp only [rawPair,smul_dotProduct,dotProduct_smul,smul_eq_mul,mul_assoc,mul_left_comm]

theorem poly_raw (f : State n) (c : Fin n → ℝ) :
    poly c (rawPair f)=sq (rowTotal f c) := by
  rw [poly_group,sq,rowTotal,sum_dotProduct]
  refine sum_congr rfl fun i _ => ?_
  rw [dotProduct_sum]
  refine sum_congr rfl fun k _ => ?_
  rw [rows_product,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,mul_assoc]

theorem poly_touch (f : State n) (c : Fin n → ℝ) :
    poly c (touch (rawPair f))=∑ i,(c i)^2*sq (rowChange f i c) := by
  rw [poly_group]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · simp only [touch,ite_true,rows_product,sq,pow_two]
  · intro k _ hk
    simp [touch,Ne.symm hk]
  · simp

theorem poly_twice (f : State n) (c : Fin n → ℝ) :
    poly c (twice (rawPair f))=∑ i,(c i)^2*(∑ j,(c j)^2*(2*cost i j f)) := by
  rw [poly_group]
  apply sum_congr rfl
  intro i _
  rw [sum_eq_single i]
  · rw [←pow_two]
    congr 1
    apply sum_congr rfl
    intro j _
    rw [sum_eq_single j]
    · have h : rawPair f i j i j=2*cost i j f := by
        change sq (diff i j f)=_
        rw [dot_sq,cost_twice]
      simp only [twice,and_self,ite_true,h,pow_two]
    · intro l _ hl; simp [twice,Ne.symm hl]
    · simp
  · intro k _ hk
    simp [twice,Ne.symm hk]
  · simp

#print axioms poly_group
#print axioms rows_product
#print axioms poly_raw
#print axioms poly_touch
#print axioms poly_twice
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem one_row_cancel (f : State n) (c : Fin n → ℝ) (hc : ∑ i,c i=0) (i : Fin n) :
    -4*(c i^2*sq (rowChange f i c)) + 2*(c i^2*(∑ j,c j^2*(2*cost i j f))) =
      2*c i^2*pairAverage f c := by
  have h := row_square f i c
  rw [hc,mul_zero,zero_mul] at h
  have e : (∑ j,c j^2*(2*cost i j f))=2*(∑ j,c j^2*cost i j f) := by
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [e,pairAverage]
  linear_combination (-2*c i^2)*h

theorem quartic_identity (f : State n) (c : Fin n → ℝ) (hc : ∑ i,c i=0) :
    poly c (joint f) = sq (rowTotal f c)+2*sq c*pairAverage f c := by
  rw [poly_cut,poly_raw,poly_touch,poly_twice,dot_sq c]
  have h := sum_congr (s₁:=univ) (s₂:=univ) rfl
    (fun i _ => one_row_cancel f c hc i)
  simp only [sum_add_distrib,←mul_sum,←sum_mul] at h
  linarith only [h]

theorem signed_nonpositive (f : State n) (p : Fin n → ℝ) (hp : ∀ i,0≤p i) (o : Fin n) :
    pairAverage f (balance p o)≤0 := by
  let c := balance p o
  have hc : ∑ i,c i=0 := sum_balance p o
  have h : poly c (joint f)≤0 := charged_nonpositive f p hp o
  rw [quartic_identity f c hc] at h
  by_cases hz : c=0
  · change pairAverage f c≤0
    simp [hz,pairAverage]
  have hi : 0 < sq c := lt_of_le_of_ne (dot_pos c) (Ne.symm (mt dotProduct_self_eq_zero.mp hz))
  apply nonpos_of_mul_nonpos_right _ (show 0<2*sq c by positivity)
  linarith only [h,dot_pos (rowTotal f c),show sq (rowTotal f c)=
    rowTotal f c ⬝ᵥ rowTotal f c from rfl]

#print axioms one_row_cancel
#print axioms quartic_identity
#print axioms signed_nonpositive
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem pair_matrix (f : State n) (c : Fin n → ℝ) :
    pairAverage f c=c ⬝ᵥ costs f *ᵥ c := by
  simp only [pairAverage,mulVec,dotProduct,costs,of_apply,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem site_dot (o : Fin n) (s : ℝ) (v : Fin n → ℝ) : atSite o s ⬝ᵥ v=s*v o := by
  simp [atSite,dotProduct,ite_mul]

theorem star_expand (f : State n) (p : Fin n → ℝ) (o : Fin n) :
    pairAverage f (balance p o)=pairAverage f p-2*(∑ i,p i)*(∑ j,p j*cost o j f) := by
  let s := ∑ i,p i
  let a := atSite o s
  have e : (costs f *ᵥ a) o=0 := by
    simp [a,costs,atSite,mulVec,dotProduct,mul_ite,cost_self]
  have g : (costs f *ᵥ p) o=∑ j,p j*cost o j f := by
    simp only [mulVec,costs,of_apply,dotProduct,mul_comm]
  have h : p ⬝ᵥ costs f *ᵥ a=a ⬝ᵥ costs f *ᵥ p := by
    rw [symmetry_dot _ (costs_symm f),dotProduct_comm]
  rw [pair_matrix,pair_matrix]
  change (p-a) ⬝ᵥ costs f *ᵥ (p-a)=p ⬝ᵥ costs f *ᵥ p-2*s*_
  rw [mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,h,site_dot,site_dot,e,g]
  ring

/-- Weighted star inequality on qubit words. The center can receive weight. -/
theorem star_bound (f : State n) (p : Fin n → ℝ) (hp : ∀ i,0≤p i) (o : Fin n) :
    (∑ i,∑ j,p i*p j*cost i j f)≤2*(∑ i,p i)*(∑ j,p j*cost o j f) := by
  have h := signed_nonpositive f p hp o
  rwa [star_expand,sub_nonpos] at h

theorem two_step (f : State n) {M : Weights n}
    (hs : Mᵀ=M) (hp : ∀ i j,0≤M i j) (hr : ∀ i,∑ j,M i j=1) :
    weighted (M*M) f≤2*weighted M f := by
  have he := sum_gram f M
  rw [hs] at he
  rw [←he]
  rw [weighted,mul_sum]
  refine sum_le_sum fun i _ => ?_
  simpa only [hr i,mul_one] using star_bound f (M i) (hp i) i

#print axioms pair_matrix
#print axioms site_dot
#print axioms star_expand
#print axioms star_bound
#print axioms two_step
end QubitExchange


namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

structure Graph (G : Weights n) : Prop where
  symm : Gᵀ=G
  nn : ∀ i j,0≤G i j
  loop : ∀ i,G i i=0

noncomputable def deg (G : Weights n) (i : Fin n) := ∑ j,G i j

noncomputable def scalar (G : Weights n) (v : Fin n → ℝ) :=
  ∑ i,∑ j,G i j*(v i-v j)^2

def approximates (G H : Weights n) (r : ℝ) : Prop :=
    ∀ v,|scalar H v-scalar G v|≤r*scalar G v

noncomputable def exposure (G : Weights n) (f : State n) (k : Fin n) :=
    ∑ i,deg G i*cost k i f

noncomputable def position (k i : Fin n) : ℝ := if k=i then 1 else 0

theorem degree_nonneg {G : Weights n} (h : Graph G) (i : Fin n) : 0≤deg G i :=
    sum_nonneg fun j _ => h.nn i j

theorem cost_nonnegative {G : Weights n} (h : Graph G) (f : State n) :
    0≤weighted G f :=
  sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (h.nn i j) (cost_nonneg _ _ _)

theorem row_scalar (G : Weights n) (v : Fin n → ℝ) :
    (∑ i,∑ j,G i j*v i)=∑ i,deg G i*v i := by
  simp only [deg,←sum_mul]

theorem column_scalar {G : Weights n} (h : Graph G) (v : Fin n → ℝ) :
    (∑ i,∑ j,G i j*v j)=∑ j,deg G j*v j := by
  rw [sum_comm]
  simp only [deg,←sum_mul]
  exact sum_congr rfl fun i _ =>
    congrArg (· * v i) (sum_congr rfl fun j _ => symm_at h.symm _ _)

theorem scalar_position {G : Weights n} (h : Graph G) (k : Fin n) :
    scalar G (position k)=2*deg G k := by
  have he (i j : Fin n) : G i j*(position k i-position k j)^2 =
      G i j*position k i+G i j*position k j := by
    by_cases e : i=j
    · subst j; simp [h.loop]
    unfold position
    split_ifs <;> first | ring1 | grind
  simp only [scalar,he,sum_add_distrib,row_scalar G (position k),column_scalar h (position k)]
  simp [position,mul_ite,two_mul]

theorem degree_error {G H : Weights n} {r : ℝ}
    (hg : Graph G) (hh : Graph H) (ha : approximates G H r) (i : Fin n) :
    |deg H i-deg G i|≤r*deg G i := by
  have he := ha (position i)
  rw [scalar_position hg,scalar_position hh,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)] at he
  linarith only [he]

#print axioms degree_nonneg
#print axioms cost_nonnegative
#print axioms row_scalar
#print axioms column_scalar
#print axioms scalar_position
#print axioms degree_error
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

theorem change_square (k i : Fin n) (f : State n) :
    QubitExchange.sq (diff k i f)=2*cost k i f := by rw [dot_sq,cost_twice]

theorem one_anchor (k i j : Fin n) (f : State n) (h : i≠j) :
    QubitExchange.sq (diff k i f-diff k j f)=cost i j f+cost k i f+cost k j f := by
  have he := diff_inner k i j f
  rw [ite_eq_right h] at he
  rw [QubitExchange.sq,sub_dotProduct,dotProduct_sub,dotProduct_sub,dotProduct_comm (diff k j f) (diff k i f)]
  have h1 := change_square k i f
  have h2 := change_square k j f
  unfold QubitExchange.sq at h1 h2
  linarith only [h1,h2,he]

noncomputable def probe (f : State n) (k : Fin n) (x : Bits n) (i : Fin n) :=
    diff k i f x

theorem probe_sum {G : Weights n} (hg : Graph G) (k : Fin n) (f : State n) :
    (∑ x,scalar G (probe f k x))=weighted G f+2*exposure G f k := by
  have he (i j : Fin n) :
      (∑ x,G i j*(probe f k x i-probe f k x j)^2) =
       G i j*cost i j f+G i j*cost k i f+G i j*cost k j f := by
    by_cases h : i=j
    · subst j; simp [hg.loop]
    rw [←mul_sum]
    have h0 := one_anchor k i j f h
    rw [dot_sq] at h0
    simp only [Pi.sub_apply] at h0
    simp only [probe,h0,mul_add]
  have hc : (∑ x,scalar G (probe f k x))=
      ∑ i,∑ j,∑ x,G i j*(probe f k x i-probe f k x j)^2 := by
    unfold scalar
    rw [sum_comm]
    exact sum_congr rfl fun i _ => sum_comm
  rw [hc]
  simp only [he,sum_add_distrib,row_scalar G (fun i => cost k i f),
    column_scalar hg (fun i => cost k i f),weighted,exposure]
  ring

theorem exposure_error {G H : Weights n} {r : ℝ}
    (hg : Graph G) (hh : Graph H) (ha : approximates G H r) (k : Fin n) (f : State n) :
    |exposure H f k-exposure G f k|≤r*exposure G f k := by
  rw [exposure,exposure,←sum_sub_distrib,mul_sum]
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  rw [←sub_mul,abs_mul,abs_of_nonneg (cost_nonneg k i f),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (degree_error hg hh ha i) (cost_nonneg k i f)

theorem anchored_bound {G H : Weights n} {r : ℝ}
    (hg : Graph G) (hh : Graph H) (ha : approximates G H r) (k : Fin n) (f : State n) :
    |weighted H f-weighted G f|≤r*(weighted G f+4*exposure G f k) := by
  have he : |(∑ x,scalar H (probe f k x))-(∑ x,scalar G (probe f k x))|≤
      r*(∑ x,scalar G (probe f k x)) := by
    rw [←sum_sub_distrib,mul_sum]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun x _ => ha _)
  rw [probe_sum hh,probe_sum hg,abs_le] at he
  have hc := abs_le.mp (exposure_error hg hh ha k f)
  rw [abs_le]
  constructor <;> linarith only [he.1,he.2,hc.1,hc.2]

#print axioms change_square
#print axioms one_anchor
#print axioms probe_sum
#print axioms exposure_error
#print axioms anchored_bound
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

def incident (A : Finset (Fin n)) (G : Weights n) : Prop :=
  ∀ i j, G i j≠0 → i∈A ∨ j∈A

noncomputable def inside (A : Finset (Fin n)) (w : Fin n → ℝ) (f : State n) (k : Fin n) :=
  ∑ i ∈ A,w i * cost k i f

theorem distance_route (f : State n) (i j k : Fin n) :
    cost k j f ≤ 2*(cost i j f+cost k i f) := by
  have h := path_two f k j i 1 1 (by norm_num) (by norm_num)
  linarith only [h]

theorem incident_edge {G : Weights n} {A : Finset (Fin n)}
    (hg : Graph G) (hc : incident A G) (f : State n) (k i j : Fin n) :
    G i j*(cost k i f+cost k j f) ≤
      2*(G i j * cost i j f) +
      3*(G i j*(if i∈A then cost k i f else 0)+G i j*(if j∈A then cost k j f else 0)) := by
  by_cases he : G i j=0
  · simp [he]
  have hp := hg.nn i j
  have h1 := mul_le_mul_of_nonneg_left (distance_route f i j k) hp
  have h2 := mul_le_mul_of_nonneg_left (distance_route f j i k) hp
  rw [cost_reverse j i] at h2
  have h3 := mul_nonneg hp (cost_nonneg k i f)
  have h4 := mul_nonneg hp (cost_nonneg k j f)
  rcases hc i j he with h|h
  · rw [ite_eq_left h]
    split <;> linarith only [h1,h4]
  · rw [ite_eq_left h]
    split <;> linarith only [h2,h3]

theorem sum_two {G : Weights n} (hg : Graph G) (v : Fin n → ℝ) :
    (∑ i,∑ j,G i j*(v i+v j))=2*(∑ i,deg G i*v i) := by
  simp only [mul_add,sum_add_distrib,row_scalar G v,column_scalar hg v,two_mul]

theorem incident_exposure {G : Weights n} {A : Finset (Fin n)}
    (hg : Graph G) (hc : incident A G) (f : State n) (k : Fin n) :
    exposure G f k ≤ weighted G f+3*inside A (deg G) f k := by
  let v (i) := if i∈A then cost k i f else 0
  have ht : (∑ i,∑ j,G i j*(cost k i f+cost k j f)) ≤
      ∑ i,∑ j,(2*(G i j*cost i j f)+3*(G i j*(v i+v j))) := by
    apply sum_le_sum
    intro i _
    apply sum_le_sum
    intro j _
    rw [mul_add (G i j) (v i)]
    exact incident_edge hg hc f k i j
  have e : (∑ i,deg G i*v i)=inside A (deg G) f k := by
    simp [v,mul_ite,inside]
  rw [sum_two hg (fun i => cost k i f)] at ht
  simp only [sum_add_distrib,←mul_sum,sum_two hg v,e] at ht
  unfold exposure weighted
  linarith only [ht]

theorem incident_bound {G H : Weights n} {A : Finset (Fin n)} {r : ℝ}
    (hg : Graph G) (hh : Graph H) (hc : incident A G) (hr : 0≤r)
    (ha : approximates G H r) (f : State n) (k : Fin n) :
    |weighted H f-weighted G f|≤r*(5*weighted G f+12*inside A (deg G) f k) := by
  apply (anchored_bound hg hh ha k f).trans
  apply mul_le_mul_of_nonneg_left _ hr
  linarith only [incident_exposure hg hc f k]

#print axioms distance_route
#print axioms incident_edge
#print axioms sum_two
#print axioms incident_exposure
#print axioms incident_bound
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

structure Law (p : Fin n → ℝ) : Prop where
  nn : ∀ i,0≤p i
  total : ∑ i,p i=1

noncomputable def independent (p : Fin n → ℝ) : Weights n :=
  Matrix.of fun i j => p i*p j

noncomputable def unloop (G : Weights n) : Weights n :=
  Matrix.of fun i j => if i=j then 0 else G i j

theorem graph_clean {G : Weights n} (hs : Gᵀ=G) (hn : ∀ i j,0≤G i j) :
    Graph (unloop G) := by
  constructor
  · ext i j
    by_cases e : i=j
    · subst j;rfl
    simp [unloop,e,Ne.symm e,symm_at hs j i]
  · intro i j
    simp only [unloop,of_apply]
    split
    · exact le_rfl
    · exact hn i j
  · intro i
    simp [unloop]

theorem unloop_scalar (G : Weights n) (v : Fin n → ℝ) : scalar (unloop G) v=scalar G v := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j; simp
  simp [unloop,h]

theorem unloop_exchange (G : Weights n) (f : State n) :
    weighted (unloop G) f=weighted G f := by
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j; simp [cost_self]
  simp [unloop,h]

theorem product_symm (p : Fin n → ℝ) : (independent p)ᵀ=independent p := by
  ext i j
  exact mul_comm _ _

theorem product_graph {p : Fin n → ℝ} (hp : Law p) : Graph (unloop (independent p)) :=
  graph_clean (product_symm p) (fun i j => mul_nonneg (hp.nn i) (hp.nn j))

theorem product_cost (p : Fin n → ℝ) (f : State n) :
    weighted (independent p) f=∑ k,p k*(∑ i,p i*cost k i f) := by
  simp only [weighted,independent,of_apply,mul_sum,mul_assoc]

theorem unloop_degree {p : Fin n → ℝ} (hp : Law p) (i : Fin n) :
    deg (unloop (independent p)) i≤p i := by
  calc
    _ ≤ (∑ j,p i*p j) := by
      refine sum_le_sum fun j _ => ?_
      simp only [unloop,independent,of_apply]
      split
      · exact mul_nonneg (hp.nn _) (hp.nn _)
      · exact le_rfl
    _ = p i := by rw [←mul_sum,hp.total,mul_one]

theorem average_bound {p : Fin n → ℝ} (hp : Law p) (x : ℝ)
    (g : Fin n → ℝ) (h : ∀ k,x≤g k) : x≤∑ k,p k*g k := by
  calc
    x = ∑ k,p k*x := by rw [←sum_mul,hp.total,one_mul]
    _ ≤ _ := sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (h k) (hp.nn k)

#print axioms graph_clean
#print axioms unloop_scalar
#print axioms unloop_exchange
#print axioms product_symm
#print axioms product_graph
#print axioms product_cost
#print axioms unloop_degree
#print axioms average_bound
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

theorem avg_affine {p : Fin n → ℝ} (hp : Law p) (a b : ℝ) (g : Fin n → ℝ) :
    (∑ k,p k*(a+b*g k))=a+b*(∑ k,p k*g k) := by
  simp only [mul_add,sum_add_distrib,←sum_mul,hp.total,one_mul]
  rw [mul_sum]
  congr 1
  exact sum_congr rfl fun i _ => by ring

theorem averaged_anchor {G H : Weights n} {p : Fin n → ℝ} {r : ℝ}
    (hg : Graph G) (hh : Graph H) (ha : approximates G H r)
    (hp : Law p) (f : State n) :
    |weighted H f-weighted G f| ≤
      r*(weighted G f+4*(∑ k,p k*exposure G f k)) := by
  rw [mul_add]
  have hx (k : Fin n) : |weighted H f-weighted G f|≤
      r*weighted G f+r*4*exposure G f k := by
    have he := anchored_bound hg hh ha k f
    rwa [mul_add,←mul_assoc] at he
  have hy := average_bound hp _ _ hx
  rw [avg_affine hp (r*weighted G f) (r*4) (fun k => exposure G f k)] at hy
  linarith only [hy]

theorem transfer_product {M : Weights n} {p : Fin n → ℝ} {r : ℝ}
    (hs : Mᵀ=M) (hn : ∀ i j,0≤M i j)
    (hp : Law p) (hr : 0≤r) (hh : approximates (independent p) M r) (f : State n) :
    |weighted M f-weighted (independent p) f|≤5*r*weighted (independent p) f := by
  have he : approximates (unloop (independent p)) (unloop M) r := by
    intro v
    rw [unloop_scalar,unloop_scalar]
    exact hh v
  have ht := averaged_anchor (product_graph hp) (graph_clean hs hn) he hp f
  rw [unloop_exchange,unloop_exchange] at ht
  have hx : (∑ k,p k*exposure (unloop (independent p)) f k) ≤ weighted (independent p) f := by
    rw [product_cost]
    exact sum_le_sum fun k _ => mul_le_mul_of_nonneg_left
      (sum_le_sum fun i _ => mul_le_mul_of_nonneg_right (unloop_degree hp i) (cost_nonneg _ _ _))
      (hp.nn k)
  linarith only [ht,mul_le_mul_of_nonneg_left hx hr]

theorem lower_product {M : Weights n} {p : Fin n → ℝ}
    (hs : Mᵀ=M) (hn : ∀ i j,0≤M i j) (hp : Law p)
    (hh : approximates (independent p) M (1/10)) (f : State n) :
    weighted (independent p) f≤2*weighted M f := by
  have he := abs_le.mp (transfer_product hs hn hp (by norm_num) hh f)
  linarith only [he.1]

#print axioms avg_affine
#print axioms averaged_anchor
#print axioms transfer_product
#print axioms lower_product
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def flow (p : Fin n → ℝ) (M : Weights n) : Weights n :=
    Matrix.of fun i j => p i*M i j

structure Reversible (p : Fin n → ℝ) (M : Weights n) : Prop where
  law : Law p
  nn : ∀ i j,0≤M i j
  row : ∀ i,∑ j,M i j=1
  detail : ∀ i j,p i*M i j=p j*M j i

theorem Reversible.symm {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M) :
    (flow p M)ᵀ=flow p M := by
  ext i j
  exact h.detail j i

theorem Reversible.weights {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M)
    (i j : Fin n) : 0≤flow p M i j := mul_nonneg (h.law.nn i) (h.nn i j)

theorem Reversible.column {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M)
    (j : Fin n) : ∑ i,p i*M i j=p j := by
  simp_rw [h.detail _ j]
  rw [←mul_sum,h.row,mul_one]

theorem Reversible.paths {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M)
    (i j : Fin n) :
    p i*(M*M) i j=∑ k,p k*(M k i*M k j) := by
  rw [Matrix.mul_apply,mul_sum]
  apply sum_congr rfl
  intro k _
  rw [←mul_assoc,h.detail i k,mul_assoc]

theorem Reversible.double {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M) :
    Reversible p (M*M) := by
  refine ⟨h.law,?_,?_,?_⟩
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.nn _ _) (h.nn _ _)
  · intro i
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [←mul_sum,h.row,mul_one]
  · intro i j
    rw [h.paths,h.paths]
    exact sum_congr rfl fun k _ => by rw [mul_comm (M k i)]

theorem reversible_star {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M) (f : State n) :
    weighted (flow p (M*M)) f≤2*weighted (flow p M) f := by
  have he : weighted (flow p (M*M)) f =
      ∑ i,p i*(∑ j,∑ k,M i j*M i k*cost j k f) := by
    simp only [weighted,flow,of_apply,h.paths,sum_mul,mul_sum,mul_assoc]
    conv_rhs => rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_comm
  rw [he,weighted,mul_sum]
  apply sum_le_sum
  intro i _
  have hb := mul_le_mul_of_nonneg_left (star_bound f (M i) (h.nn i) i) (h.law.nn i)
  rw [h.row,mul_one,mul_left_comm (p i)] at hb
  simpa only [flow,of_apply,mul_assoc,mul_sum] using hb

#print axioms Reversible.symm
#print axioms Reversible.weights
#print axioms Reversible.column
#print axioms Reversible.paths
#print axioms Reversible.double
#print axioms reversible_star
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def moment (p v : Fin n → ℝ) := ∑ i,p i*v i
noncomputable def mass (p v : Fin n → ℝ) := ∑ i,p i*(v i)^2
noncomputable def center (p v : Fin n → ℝ) : Fin n → ℝ := fun i => v i-moment p v
noncomputable def pair (p v w : Fin n → ℝ) := ∑ i,p i*v i*w i

theorem mass_nn {p : Fin n → ℝ} (hp : Law p) (v : Fin n → ℝ) : 0≤mass p v :=
    sum_nonneg fun i _ => mul_nonneg (hp.nn i) (sq_nonneg _)

theorem zero_moment {p : Fin n → ℝ} (hp : Law p) (v : Fin n → ℝ) :
    moment p (center p v)=0 := by
  simp only [moment,center,mul_sub,sum_sub_distrib,←sum_mul,hp.total,one_mul,sub_self]

theorem center_scalar (G : Weights n) (p v : Fin n → ℝ) :
    scalar G (center p v)=scalar G v := by
  simp only [scalar,center,sub_sub_sub_cancel_right]

theorem mass_cauchy {p : Fin n → ℝ} (hp : Law p) {r : ℝ} (hr : 0≤r)
    (v w : Fin n → ℝ) (he : mass p w≤r^2*mass p v) :
    |pair p v w| ≤ r*mass p v := by
  have hh := sum_mul_sq_le_sq_mul_sq univ
    (fun i => Real.sqrt (p i)*v i) (fun i => Real.sqrt (p i)*w i)
  have hm (i : Fin n) : Real.sqrt (p i)*v i*(Real.sqrt (p i)*w i)=p i*v i*w i := by
    rw [mul_mul_mul_comm,Real.mul_self_sqrt (hp.nn i),mul_assoc]
  simp only [hm,mul_pow,Real.sq_sqrt (hp.nn _)] at hh
  change pair p v w ^ 2 ≤ mass p v * mass p w at hh
  apply le_of_sq_le_sq _ (mul_nonneg hr (mass_nn hp v))
  rw [sq_abs]
  exact (hh.trans (mul_le_mul_of_nonneg_left he (mass_nn hp v))).trans_eq (by ring)

theorem Reversible.moment {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M)
    (v : Fin n → ℝ) : moment p (M *ᵥ v)=moment p v := by
  simp only [SparseTransfer.moment,mulVec,dotProduct,mul_sum]
  rw [sum_comm]
  simp only [←mul_assoc,←sum_mul,h.column]

theorem balanced_form {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M)
    (v : Fin n → ℝ) : scalar (flow p M) v=2*mass p v-2*pair p v (M *ᵥ v) := by
  have ha : (∑ i,∑ j,p i*M i j*(v i)^2)=mass p v := by
    simp only [mass,←sum_mul,←mul_sum,h.row,mul_one]
  have hb : (∑ i,∑ j,p i*M i j*(v j)^2)=mass p v := by
    rw [sum_comm]
    simp only [mass,←sum_mul,h.column]
  have hc : (∑ i,∑ j,p i*M i j*(2*v i*v j))=2*pair p v (M *ᵥ v) := by
    simp only [pair,mulVec,dotProduct,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have eq (i j) : (v i-v j)^2=(v i)^2+(v j)^2-2*v i*v j := by ring
  simp only [scalar,flow,of_apply,eq,mul_sub,mul_add,sum_sub_distrib,sum_add_distrib,ha,hb,hc]
  ring

#print axioms mass_nn
#print axioms zero_moment
#print axioms center_scalar
#print axioms mass_cauchy
#print axioms Reversible.moment
#print axioms balanced_form
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

def Mix (p : Fin n → ℝ) (M : Weights n) (r : ℝ) : Prop :=
  ∀ v : Fin n → ℝ, moment p v=0 → mass p (M *ᵥ v)≤r^2*mass p v

noncomputable def refresh (p : Fin n → ℝ) : Weights n := Matrix.of fun _ j => p j

theorem refresh_reversible {p : Fin n → ℝ} (hp : Law p) : Reversible p (refresh p) :=
  ⟨hp,fun _ i => hp.nn i,fun _ => hp.total,fun i j => mul_comm (p i) (p j)⟩

theorem refresh_energy {p : Fin n → ℝ} (hp : Law p) (v : Fin n → ℝ)
    (hv : moment p v=0) : scalar (independent p) v=2*mass p v := by
  have e : refresh p *ᵥ v=0 := funext fun _ => hv
  change scalar (flow p (refresh p)) v=_
  rw [balanced_form (refresh_reversible hp),e]
  simp [pair]

theorem mix_approximates {p : Fin n → ℝ} {M : Weights n} {a r : ℝ} (h : Reversible p M)
    (ha : 0≤a) (ha' : a≤r) (hm : Mix p M a) : approximates (independent p) (flow p M) r := by
  intro v
  have hz := zero_moment h.law v
  rw [←center_scalar _ p v,←center_scalar (independent p) p v,
    refresh_energy h.law (center p v) hz,balanced_form h]
  have he := (mass_cauchy h.law ha _ _ (hm _ hz)).trans
    (mul_le_mul_of_nonneg_right ha' (mass_nn h.law _))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp he).1,(abs_le.mp he).2]

theorem mix_double {p : Fin n → ℝ} {M : Weights n} {r : ℝ} (h : Reversible p M)
    (hm : Mix p M r) : Mix p (M*M) (r^2) := by
  intro v hv
  rw [←mulVec_mulVec,pow_two (r^2),mul_assoc]
  exact (hm _ ((h.moment v).trans hv)).trans
    (mul_le_mul_of_nonneg_left (hm v hv) (sq_nonneg _))

noncomputable def iterate (M : Weights n) : ℕ → Weights n
  | 0 => M
  | k+1 => iterate M k*iterate M k

theorem iterate_reversible {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M) (k : ℕ) :
    Reversible p (iterate M k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.double

theorem iterate_mix {p : Fin n → ℝ} {M : Weights n} {r : ℝ} (h : Reversible p M)
    (hm : Mix p M r) (k : ℕ) : Mix p (iterate M k) (r^(2^k)) := by
  induction k with
  | zero => simpa [iterate] using hm
  | succ k ih =>
    rw [iterate,pow_succ (2:ℕ),pow_mul]
    exact mix_double (iterate_reversible h k) ih

theorem iterate_cost {p : Fin n → ℝ} {M : Weights n} (h : Reversible p M)
    (k : ℕ) (f : State n) : weighted (flow p (iterate M k)) f≤2^k*weighted (flow p M) f := by
  induction k with
  | zero => simp [iterate]
  | succ k ih =>
    rw [iterate,pow_succ',mul_assoc]
    exact (reversible_star (iterate_reversible h k) f).trans
      (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem weighted_walk {p : Fin n → ℝ} {M : Weights n} {r : ℝ} (h : Reversible p M)
    (hr : 0≤r) (hm : Mix p M r) (k : ℕ) (hk : r^(2^k)≤1/10) (f : State n) :
    weighted (independent p) f≤2*2^k*weighted (flow p M) f := by
  have h' := iterate_reversible h k
  apply le_trans (lower_product h'.symm h'.weights h.law
    (mix_approximates h' (by positivity) hk (iterate_mix h hm k)) f)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (iterate_cost h k f) (by norm_num)

#print axioms refresh_reversible
#print axioms refresh_energy
#print axioms mix_approximates
#print axioms mix_double
#print axioms iterate_reversible
#print axioms iterate_mix
#print axioms iterate_cost
#print axioms weighted_walk
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

/-- Each edge meets the chosen set. A reversible walk for its inside is
charged only to edges of this piece. In the application it is the lazy
reflected walk of the cluster before assigning the exterior edges. -/
structure Certificate (G : Weights n) (k : ℕ) where
  sites : Finset (Fin n)
  cover : incident sites G
  p : Fin n → ℝ
  M : Weights n
  rev : Reversible p M
  rate : ℝ
  nn : 0≤rate
  mixes : Mix p M rate
  power : rate^(2^k)≤1/10
  volume : ℝ
  vol_nn : 0≤volume
  enough : ∀ i ∈ sites,deg G i≤volume*p i
  budget : ∀ i j,i≠j → 2*volume*flow p M i j ≤ G i j

theorem paid_walk {G : Weights n} {k : ℕ} (h : Certificate G k) (f : State n) :
    2*h.volume*weighted (flow h.p h.M) f≤weighted G f := by
  simp only [weighted,mul_sum,←mul_assoc]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  by_cases e : i=j
  · subst j; simp [cost_self]
  exact mul_le_mul_of_nonneg_right (h.budget i j e) (cost_nonneg _ _ _)

theorem paid_inside {G : Weights n} {k : ℕ} (h : Certificate G k) (f : State n) (j : Fin n) :
     inside h.sites (deg G) f j≤h.volume*(∑ i,h.p i*cost j i f) := by
  rw [mul_sum]
  apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ h.sites)
    (fun i _ _ => mul_nonneg h.vol_nn (mul_nonneg (h.rev.law.nn i) (cost_nonneg _ _ _))))
  apply sum_le_sum
  intro i hi
  rw [←mul_assoc]
  exact mul_le_mul_of_nonneg_right (h.enough i hi) (cost_nonneg _ _ _)

theorem mean_inside {G : Weights n} {k : ℕ} (h : Certificate G k) (f : State n) :
    (∑ j,h.p j*inside h.sites (deg G) f j)≤2^k*weighted G f := by
  calc
    _ ≤ h.volume*weighted (independent h.p) f := by
      rw [product_cost,mul_sum]
      refine sum_le_sum fun j _ => ?_
      rw [mul_left_comm h.volume]
      exact mul_le_mul_of_nonneg_left (paid_inside h f j) (h.rev.law.nn j)
    _ ≤ h.volume*(2*2^k*weighted (flow h.p h.M) f) :=
      mul_le_mul_of_nonneg_left (weighted_walk h.rev h.nn h.mixes k h.power f) h.vol_nn
    _ = 2^k*(2*h.volume*weighted (flow h.p h.M) f) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (paid_walk h f) (by positivity)

noncomputable def factor (k : ℕ) : ℝ := 5+12*2^k

theorem star_transfer {G H : Weights n} {k : ℕ} {r : ℝ} (h : Certificate G k)
    (hg : Graph G) (hh : Graph H) (hr : 0≤r) (ha : approximates G H r) (f : State n) :
    |weighted H f-weighted G f|≤r*factor k*weighted G f := by
  have he (j) : |weighted H f-weighted G f| ≤
      r*5*weighted G f+r*12*inside h.sites (deg G) f j := by
    linarith only [incident_bound hg hh h.cover hr ha f j]
  have hu := average_bound h.rev.law _ _ he
  rw [avg_affine h.rev.law _ _ (fun j => inside h.sites (deg G) f j)] at hu
  rw [factor]
  linarith only [hu,mul_le_mul_of_nonneg_left (mean_inside h f) hr]

#print axioms paid_walk
#print axioms paid_inside
#print axioms mean_inside
#print axioms star_transfer
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {ι : Type} [Fintype ι]

noncomputable def quantum (G : Weights n) : Matrix (Bits n) (Bits n) ℂ :=
   (1/2:ℂ) • (∑ i,∑ j,(G i j : ℂ) • (1-exchange i j))

theorem quantum_form (G : Weights n) (w : Wave n) :
    energy (quantum G) w=(weighted G (realPart w)+weighted G (imagPart w))/2 := by
  have e : quantum G=cx ((1/2:ℝ) • interaction G) := by
    rw [cx_smul,interaction_cx]
    simp [quantum]
  rw [e,cx_energy]
  simp only [smul_mulVec,dotProduct_smul,smul_eq_mul,weighted_form]
  ring

theorem weighted_sum (F : ι → Weights n) (f : State n) :
    weighted (∑ i,F i) f=∑ i,weighted (F i) f := by
  simp only [weighted,Matrix.sum_apply,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_comm

theorem all_stars_real {G H : ι → Weights n} {k : ℕ} {r : ℝ}
    (hc : ∀ i,Certificate (G i) k) (hg : ∀ i,Graph (G i)) (hh : ∀ i,Graph (H i))
    (hr : 0≤r) (ha : ∀ i,approximates (G i) (H i) r) (f : State n) :
    |weighted (∑ i,H i) f-weighted (∑ i,G i) f| ≤ r*factor k*weighted (∑ i,G i) f := by
  rw [weighted_sum,weighted_sum,←sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => star_transfer (hc i) (hg i) (hh i) hr (ha i) f)

theorem all_stars {G H : ι → Weights n} {k : ℕ} {r : ℝ}
    (hc : ∀ i,Certificate (G i) k) (hg : ∀ i,Graph (G i)) (hh : ∀ i,Graph (H i))
    (hr : 0≤r) (ha : ∀ i,approximates (G i) (H i) r) (w : Wave n) :
    |energy (quantum (∑ i,H i)) w-energy (quantum (∑ i,G i)) w| ≤
       r*factor k*energy (quantum (∑ i,G i)) w := by
  have h1 := abs_le.mp (all_stars_real hc hg hh hr ha (realPart w))
  have h2 := abs_le.mp (all_stars_real hc hg hh hr ha (imagPart w))
  rw [quantum_form,quantum_form,abs_le]
  constructor <;> linarith only [h1.1,h1.2,h2.1,h2.2]

theorem assemble {G H : ι → Weights n} {k : ℕ} {eps : ℝ}
    (hc : ∀ i,Certificate (G i) k) (hg : ∀ i,Graph (G i)) (hh : ∀ i,Graph (H i))
    (he : 0≤eps) (ha : ∀ i,approximates (G i) (H i) (eps/factor k)) (w : Wave n) :
    |energy (quantum (∑ i,H i)) w-energy (quantum (∑ i,G i)) w| ≤
       eps*energy (quantum (∑ i,G i)) w := by
  have hf : 0<factor k := by unfold factor; positivity
  have h := all_stars hc hg hh (div_nonneg he hf.le) ha w
  rwa [div_mul_cancel₀ _ hf.ne'] at h

#print axioms quantum_form
#print axioms weighted_sum
#print axioms all_stars_real
#print axioms all_stars
#print axioms assemble
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def lazyWalk (B : Weights n) : Weights n := (1/2 : ℝ) • (B+1)

theorem lazy_entry (B : Weights n) (i j : Fin n) :
    lazyWalk B i j=(B i j+(if i=j then 1 else 0))/2 := by
  simp only [lazyWalk,Matrix.smul_apply,Matrix.add_apply,smul_eq_mul,Matrix.one_apply]
  ring

theorem lazy_reversible {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B) :
    Reversible p (lazyWalk B) := by
  refine ⟨h.law,?_,?_,?_⟩
  · intro i j
    rw [lazy_entry]
    have := h.nn i j
    split <;> positivity
  · intro i
    simp only [lazy_entry,←sum_div,sum_add_distrib,h.row]
    simp
  · intro i j
    by_cases he : i=j
    · subst j; rfl
    rw [lazy_entry,lazy_entry,ite_eq_right he,ite_eq_right (Ne.symm he),
      add_zero,add_zero,←mul_div_assoc,←mul_div_assoc,h.detail]

theorem pair_self (p v : Fin n → ℝ) : pair p v v=mass p v := by
  simp only [pair,mass,pow_two,mul_assoc]

theorem pair_linear (p v w : Fin n → ℝ) (B : Weights n) :
    pair p v (B *ᵥ w)=∑ i,∑ j,p i*B i j*(v i*w j) := by
  simp only [pair,mulVec,dotProduct,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem rearrange {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B)
    (v w : Fin n → ℝ) : pair p v (B *ᵥ w)=pair p w (B *ᵥ v) := by
  rw [pair_linear,pair_linear,sum_comm]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => by rw [h.detail,mul_comm (v j)]

theorem lazy_pair (p v : Fin n → ℝ) (B : Weights n) :
    pair p v (lazyWalk B *ᵥ v)=(pair p v (B *ᵥ v)+mass p v)/2 := by
  rw [lazyWalk,smul_mulVec,add_mulVec,one_mulVec,pair,pair,mass,←sum_add_distrib,sum_div]
  apply sum_congr rfl
  intro i _
  simp only [Pi.smul_apply,Pi.add_apply,smul_eq_mul]
  ring

theorem lazy_positive {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B)
    (v : Fin n → ℝ) : 0≤pair p v (lazyWalk B *ᵥ v) := by
  have hs : 0 ≤ ∑ i,∑ j,p i*B i j*(v i+v j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (h.law.nn i) (h.nn i j)) (sq_nonneg _)
  have he : (∑ i,∑ j,p i*B i j*(v i+v j)^2)=
      scalar (flow p B) v+4*pair p v (B *ᵥ v) := by
    rw [pair_linear,scalar]
    simp only [flow,of_apply,mul_sum,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  rw [he,balanced_form h] at hs
  rw [lazy_pair]
  linarith only [hs]

#print axioms lazy_entry
#print axioms lazy_reversible
#print axioms pair_self
#print axioms pair_linear
#print axioms rearrange
#print axioms lazy_pair
#print axioms lazy_positive
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

theorem pair_subtract {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B)
    (v w : Fin n → ℝ) (r : ℝ) :
    pair p (w-r • v) (B *ᵥ (w-r • v))=
      pair p w (B *ᵥ w)-2*r*pair p w (B *ᵥ v)+r^2*pair p v (B *ᵥ v) := by
  have he := rearrange h v w
  have he' : pair p (w-r • v) (B *ᵥ (w-r • v))=
      pair p w (B *ᵥ w)-r*pair p v (B *ᵥ w)-r*pair p w (B *ᵥ v)+r^2*pair p v (B *ᵥ v) := by
    simp only [mulVec_sub,mulVec_smul,pair,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      mul_sum,←sum_sub_distrib,←sum_add_distrib]
    exact sum_congr rfl fun _ _ => by ring
  rw [he',he]
  ring

theorem positive_norm {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B)
    {r : ℝ} (hr : 0<r) (hn : ∀ v,0≤pair p v (B *ᵥ v))
    (hv : ∀ v,moment p v=0 → pair p v (B *ᵥ v)≤r*mass p v) : Mix p B r := by
  intro v hz
  let w := B *ᵥ v
  have hw : moment p w=0 := (h.moment v).trans hz
  have he := hn (w-r • v)
  have hm : pair p w (B *ᵥ v)=mass p w := pair_self _ _
  rw [pair_subtract h,hm] at he
  apply le_of_mul_le_mul_left _ hr
  change r*mass p w≤_
  linarith only [he,hv w hw,mul_le_mul_of_nonneg_left (hv v hz) (sq_nonneg r)]

def Poincare (p : Fin n → ℝ) (B : Weights n) (d : ℝ) : Prop :=
  ∀ v : Fin n → ℝ,moment p v=0 → 2*d*mass p v≤scalar (flow p B) v

theorem lazy_mix {p : Fin n → ℝ} {B : Weights n} {d : ℝ}
    (h : Reversible p B) (hd : d<2) (he : Poincare p B d) :
    Mix p (lazyWalk B) (1-d/2) := by
  apply positive_norm (lazy_reversible h) (by linarith only [hd]) (lazy_positive h)
  intro v hv
  rw [lazy_pair]
  have hh := he v hv
  rw [balanced_form h] at hh
  linarith only [hh]

#print axioms pair_subtract
#print axioms positive_norm
#print axioms lazy_mix
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def vol (p : Fin n → ℝ) (s : Finset (Fin n)) := ∑ i ∈ s,p i
noncomputable def lighter (v : Fin n → ℝ) := univ.filter fun i => 0<v i

theorem vol_mono {p : Fin n → ℝ} (hp : Law p) {s t : Finset (Fin n)} (h : s ⊆ t) :
    vol p s≤vol p t := sum_le_sum_of_subset_of_nonneg h fun i _ _ => hp.nn i

theorem median_exists {p : Fin n → ℝ} (hp : Law p) (v : Fin n → ℝ) :
    ∃ m : ℝ,vol p (univ.filter fun i => v i < m)≤1/2 ∧
      vol p (univ.filter fun i => m < v i)≤1/2 := by
  have hn : (univ : Finset (Fin n)).Nonempty := by
    by_contra he
    have hh := hp.total
    rw [not_nonempty_iff_eq_empty.mp he,sum_empty] at hh
    norm_num at hh
  let good := univ.filter fun i => 1/2 ≤ vol p (univ.filter fun j => v j≤v i)
  have hg : good.Nonempty := by
    obtain ⟨i,hi,hm⟩ := exists_max_image _ v hn
    refine ⟨i,mem_filter.mpr ⟨hi,?_⟩⟩
    rw [filter_true_of_mem hm,vol,hp.total]
    norm_num
  obtain ⟨i,hi,hm⟩ := exists_min_image _ v hg
  refine ⟨v i,?_,?_⟩
  · let s := univ.filter fun j => v j<v i
    by_cases hs : s.Nonempty
    · obtain ⟨j,hj,hx⟩ := exists_max_image s v hs
      have hj' : j ∉ good := fun h => (not_le.mpr (mem_filter.mp hj).2) (hm j h)
      have he : vol p (univ.filter fun k => v k≤v j)<1/2 :=
        lt_of_not_ge fun h => hj' (mem_filter.mpr ⟨mem_univ _,h⟩)
      exact (vol_mono hp (fun k hk => mem_filter.mpr ⟨mem_univ _,hx k hk⟩)).trans he.le
    · change vol p s ≤ _
      rw [not_nonempty_iff_eq_empty.mp hs,vol,sum_empty]
      norm_num
  · have h1 := (mem_filter.mp hi).2
    have h2 := sum_filter_add_sum_filter_not univ (fun j => v j ≤ v i) p
    simp only [hp.total,not_le] at h2
    unfold vol at h1 ⊢
    linarith only [h1,h2]

#print axioms vol_mono
#print axioms median_exists
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def marker (s : Finset (Fin n)) (i : Fin n) : ℝ :=
    if i ∈ s then 1 else 0

noncomputable def variation (F : Weights n) (u : Fin n → ℝ) :=
    ∑ i,∑ j,F i j*|u i-u j|

def Expands (p : Fin n → ℝ) (B : Weights n) (φ : ℝ) : Prop :=
    ∀ s,vol p s≤1/2 → 2*φ*vol p s≤variation (flow p B) (marker s)

noncomputable def lowerLevel (u : Fin n → ℝ) (a : ℝ) (i : Fin n) :=
    u i-a*marker (lighter u) i

theorem marker_moment (p : Fin n → ℝ) (s : Finset (Fin n)) :
    moment p (marker s)=vol p s := by
  simp only [moment,marker,mul_ite,mul_one,mul_zero,vol,←sum_filter]
  simp

theorem trim_moment (p u : Fin n → ℝ) (a : ℝ) :
    moment p u=moment p (lowerLevel u a)+a*vol p (lighter u) := by
  rw [←marker_moment]
  simp only [moment,lowerLevel,mul_sub,sum_sub_distrib,mul_left_comm _ a,←mul_sum]
  ring

theorem peel {u : Fin n → ℝ} {a : ℝ} (hu : ∀ i,0≤u i)
    (hm : ∀ i ∈ lighter u,a≤u i) (i : Fin n) :
    0≤lowerLevel u a i := by
  by_cases hi : i ∈ lighter u
  · simpa [lowerLevel,marker,hi] using hm i hi
  simp [lowerLevel,marker,hi,hu i]

theorem peel_strict {u : Fin n → ℝ} {a : ℝ} (ha : 0<a)
    (k : Fin n) (he : u k=a) :
    lighter (lowerLevel u a) ⊂ lighter u := by
  have hl : lighter (lowerLevel u a) ⊆ lighter u := by
    intro i hi
    have h := (mem_filter.mp hi).2
    by_contra h0
    simp only [lowerLevel,marker,ite_eq_right h0,mul_zero,sub_zero] at h
    exact h0 (mem_filter.mpr ⟨mem_univ _,h⟩)
  have hk : k ∈ lighter u := mem_filter.mpr ⟨mem_univ _,he.symm ▸ ha⟩
  refine (ssubset_iff_of_subset hl).mpr ⟨k,hk,?_⟩
  intro hc
  have hh := (mem_filter.mp hc).2
  simp [lowerLevel,marker,hk,he] at hh

theorem peel_delta {u : Fin n → ℝ} {a : ℝ} (hu : ∀ i,0≤u i)
    (hm : ∀ i ∈ lighter u,a≤u i) (i j : Fin n) :
    |u i-u j|=|lowerLevel u a i-lowerLevel u a j|+
      a*|marker (lighter u) i-marker (lighter u) j| := by
  have z (k : Fin n) (h : k ∉ lighter u) : u k=0 :=
    le_antisymm (le_of_not_gt fun h' => h (mem_filter.mpr ⟨mem_univ _,h'⟩)) (hu k)
  by_cases hi : i ∈ lighter u <;> by_cases hj : j ∈ lighter u
  · simp [marker,lowerLevel,hi,hj]
  · simp [marker,lowerLevel,hi,hj,z j hj,abs_of_nonneg (hu i),
      abs_of_nonneg (sub_nonneg.mpr (hm i hi))]
  · simp [marker,lowerLevel,hi,hj,z i hi,abs_of_nonneg (hu j),
      abs_of_nonpos (sub_nonpos.mpr (hm j hj))]
  · simp [marker,lowerLevel,hi,hj]

theorem peel_variation (F : Weights n) {u : Fin n → ℝ} {a : ℝ} (hu : ∀ i,0≤u i)
    (hm : ∀ i ∈ lighter u,a≤u i) :
    variation F u=variation F (lowerLevel u a)+a*variation F (marker (lighter u)) := by
  simp only [variation,peel_delta hu hm,mul_add,sum_add_distrib,mul_left_comm _ a,←mul_sum]

#print axioms marker_moment
#print axioms trim_moment
#print axioms peel
#print axioms peel_strict
#print axioms peel_delta
#print axioms peel_variation
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

theorem coarea {p : Fin n → ℝ} {B : Weights n} {φ : ℝ} (hp : Law p)
    (he : Expands p B φ) (u : Fin n → ℝ) (hu : ∀ i,0≤u i) (hl : vol p (lighter u)≤1/2) :
    2*φ*moment p u ≤ variation (flow p B) u := by
  generalize hs : lighter u = s at hl
  induction s using Finset.strongInductionOn generalizing u with
  | _ s ih =>
    by_cases h : s.Nonempty
    · obtain ⟨k,hk,hm⟩ := exists_min_image s u h
      rw [←hs] at hk hm hl
      have ha := (mem_filter.mp hk).2
      have ht := peel_strict ha k rfl
      have hh := ih _ (hs ▸ ht) _ (peel hu hm) rfl ((vol_mono hp ht.1).trans hl)
      rw [trim_moment p u (u k),peel_variation _ hu hm]
      linarith only [hh,mul_le_mul_of_nonneg_left (he _ hl) ha.le]
    · have hz (i : Fin n) : u i=0 := le_antisymm
        (le_of_not_gt fun e => h ⟨i,hs ▸ mem_filter.mpr ⟨mem_univ _,e⟩⟩) (hu i)
      simp [variation,moment,hz]

theorem young_squares (φ x y : ℝ) :
    φ*|x^2-y^2|≤(x-y)^2+φ^2/2*(x^2+y^2) := by
  rcases le_total 0 (x^2-y^2) with h|h
  · rw [abs_of_nonneg h]
    nlinarith only [sq_nonneg (2*(x-y)-φ*(x+y)),sq_nonneg (φ*(x-y))]
  · rw [abs_of_nonpos h]
    nlinarith only [sq_nonneg (2*(x-y)+φ*(x+y)),sq_nonneg (φ*(x-y))]

theorem variation_bound {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B)
    (φ : ℝ) (v : Fin n → ℝ) :
    φ*variation (flow p B) (fun i => (v i)^2) ≤ scalar (flow p B) v+φ^2*mass p v := by
  have ht : (∑ i,∑ j,flow p B i j*((v i)^2+(v j)^2))=2*mass p v := by
    have h1 : (∑ i,∑ j,p i*B i j*(v j)^2)=mass p v := by
      rw [sum_comm]
      simp only [mass,←sum_mul,h.column]
    simp only [flow,of_apply,mul_add,sum_add_distrib,h1]
    simp only [mass,←sum_mul,←mul_sum,h.row,mul_one,two_mul]
  calc
    _ ≤ ∑ i,∑ j,flow p B i j*((v i-v j)^2+φ^2/2*((v i)^2+(v j)^2)) := by
      simp only [variation,mul_sum]
      refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
      rw [mul_left_comm φ]
      exact mul_le_mul_of_nonneg_left (young_squares _ _ _) (h.weights i j)
    _ = _ := by
      simp only [mul_add,sum_add_distrib] at ht
      simp only [mul_add,sum_add_distrib,mul_left_comm _ (φ^2/2),←mul_sum,scalar]
      linarith only [congrArg (fun a => φ^2/2*a) ht]

theorem small_side {p : Fin n → ℝ} {B : Weights n} {φ : ℝ} (h : Reversible p B)
    (hφ : 0≤φ) (he : Expands p B φ) (v : Fin n → ℝ) (hv : ∀ i,0≤v i)
    (hl : vol p (lighter v)≤1/2) :
    φ^2*mass p v≤scalar (flow p B) v := by
  have hs : lighter (fun i => (v i)^2) ⊆ lighter v := by
    intro i hi
    refine mem_filter.mpr ⟨mem_univ _,lt_of_le_of_ne (hv i) ?_⟩
    intro hh
    have ha := (mem_filter.mp hi).2
    change 0<(v i)^2 at ha
    rw [←hh] at ha
    norm_num at ha
  have hc := coarea h.law he _ (fun i => sq_nonneg _) ((vol_mono h.law hs).trans hl)
  change 2*φ*mass p v≤_ at hc
  linarith only [mul_le_mul_of_nonneg_left hc hφ,variation_bound h φ v]

#print axioms coarea
#print axioms young_squares
#print axioms variation_bound
#print axioms small_side
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def above (v : Fin n → ℝ) (m : ℝ) (i : Fin n) := max (v i-m) 0
noncomputable def below (v : Fin n → ℝ) (m : ℝ) (i : Fin n) := max (m-v i) 0

theorem split_pair (x y m : ℝ) :
    (max (x-m) 0-max (y-m) 0)^2+(max (m-x) 0-max (m-y) 0)^2≤(x-y)^2 := by
  rcases le_total x m with hx|hx <;> rcases le_total y m with hy|hy
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy)]
    exact le_of_eq (by ring)
  · rw [max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hy)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hx),max_eq_right (sub_nonpos.mpr hy),
      max_eq_right (sub_nonpos.mpr hx),max_eq_left (sub_nonneg.mpr hy)]
    nlinarith only [mul_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr hy)]
  · rw [max_eq_left (sub_nonneg.mpr hx),max_eq_left (sub_nonneg.mpr hy),
      max_eq_right (sub_nonpos.mpr hx),max_eq_right (sub_nonpos.mpr hy)]
    exact le_of_eq (by ring)

theorem split_scalar {p : Fin n → ℝ} {B : Weights n} (h : Reversible p B)
    (v : Fin n → ℝ) (m : ℝ) :
    scalar (flow p B) (above v m)+scalar (flow p B) (below v m)≤scalar (flow p B) v := by
  simp only [scalar,←sum_add_distrib,←mul_add]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ =>
    mul_le_mul_of_nonneg_left (split_pair _ _ _) (h.weights i j)

theorem split_mass {p v : Fin n → ℝ} (hp : Law p) (hv : moment p v=0) (m : ℝ) :
    mass p (above v m)+mass p (below v m)=mass p v+m^2 := by
  have eq (i) : p i*(above v m i)^2+p i*(below v m i)^2=
      p i*(v i)^2-2*m*(p i*v i)+p i*m^2 := by
    unfold above below
    rcases le_total (v i) m with h|h
    · rw [max_eq_right (sub_nonpos.mpr h),max_eq_left (sub_nonneg.mpr h)]
      ring
    · rw [max_eq_left (sub_nonneg.mpr h),max_eq_right (sub_nonpos.mpr h)]
      ring
  unfold moment at hv
  rw [mass,mass,←sum_add_distrib]
  simp only [eq,sum_add_distrib,sum_sub_distrib,←mul_sum,←sum_mul,hp.total,hv,mass]
  ring

theorem conductance_gap {p : Fin n → ℝ} {B : Weights n} {φ : ℝ} (h : Reversible p B)
    (hφ : 0≤φ) (he : Expands p B φ) : Poincare p B (φ^2/2) := by
  intro v hv
  obtain ⟨m,hl,hh⟩ := median_exists h.law v
  have hu : lighter (above v m)=univ.filter fun i => m<v i := by
    ext i
    simp [lighter,above,lt_max_iff]
  have hd : lighter (below v m)=univ.filter fun i => v i<m := by
    ext i
    simp [lighter,below,lt_max_iff]
  have h1 := small_side h hφ he (above v m) (fun _ => le_max_right _ _) (hu ▸ hh)
  have h2 := small_side h hφ he (below v m) (fun _ => le_max_right _ _) (hd ▸ hl)
  have hb := (add_le_add h1 h2).trans (split_scalar h v m)
  rw [←mul_add,split_mass h.law hv] at hb
  linarith only [hb,mul_nonneg (sq_nonneg φ) (sq_nonneg m)]

theorem conductance_mix {p : Fin n → ℝ} {B : Weights n} {φ : ℝ} (h : Reversible p B)
    (hφ : 0≤φ) (hu : φ≤1) (he : Expands p B φ) : Mix p (lazyWalk B) (1-φ^2/4) := by
  have hs : φ^2/2 < 2 := by nlinarith
  have hm := lazy_mix h hs (conductance_gap h hφ he)
  rw [show φ^2/2/2=φ^2/4 by ring] at hm
  exact hm

#print axioms split_pair
#print axioms split_scalar
#print axioms split_mass
#print axioms conductance_gap
#print axioms conductance_mix
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ}

structure Envelope (J : Weights n) (μ : Fin n → ℝ) : Prop where
  graph : Graph J
  upper : ∀ i,deg J i≤μ i
  positive : 0<∑ i,μ i

noncomputable def normalize (μ : Fin n → ℝ) (i : Fin n) := μ i/(∑ k,μ k)

noncomputable def reflect (J : Weights n) (μ : Fin n → ℝ) : Weights n :=
    Matrix.of fun i j => J i j/μ i + if i=j then 1-deg J i/μ i else 0

variable {J : Weights n} {μ : Fin n → ℝ}

theorem Envelope.nn (h : Envelope J μ) (i : Fin n) : 0≤μ i :=
    (degree_nonneg h.graph i).trans (h.upper i)

theorem Envelope.law (h : Envelope J μ) : Law (normalize μ) := by
  refine ⟨fun i => div_nonneg (h.nn i) h.positive.le,?_⟩
  simp only [normalize,←sum_div,div_self h.positive.ne']

theorem Envelope.free (h : Envelope J μ) (i : Fin n) : 0≤1-deg J i/μ i := by
  rcases (h.nn i).eq_or_lt with he|he
  · simp [←he]
  exact sub_nonneg.mpr ((div_le_one he).mpr (h.upper i))

theorem Envelope.fill (h : Envelope J μ) (i j : Fin n) (e : i≠j) :
    μ i*reflect J μ i j=J i j := by
  simp only [reflect,of_apply,ite_eq_right e,add_zero]
  rcases (h.nn i).eq_or_lt with he|he
  · have hi : J i j≤deg J i :=
      single_le_sum (f := J i) (fun k _ => h.graph.nn i k) (mem_univ j)
    have hz := le_antisymm (hi.trans ((h.upper i).trans he.ge)) (h.graph.nn i j)
    simp [hz]
  exact mul_div_cancel₀ _ he.ne'

theorem Envelope.norm_flow (h : Envelope J μ) (i j : Fin n) (e : i≠j) :
    (∑ k,μ k)*flow (normalize μ) (reflect J μ) i j=J i j := by
  simp only [flow,of_apply,normalize,←mul_assoc,mul_div_cancel₀ _ h.positive.ne',h.fill i j e]

theorem Envelope.rev (h : Envelope J μ) : Reversible (normalize μ) (reflect J μ) := by
  refine ⟨h.law,?_,?_,?_⟩
  · intro i j
    simp only [reflect,of_apply]
    refine add_nonneg (div_nonneg (h.graph.nn i j) (h.nn i)) ?_
    split
    · exact h.free i
    · exact le_rfl
  · intro i
    simp [reflect,sum_add_distrib,←sum_div,deg]
  · intro i j
    by_cases e : i=j
    · subst j; rfl
    apply mul_left_cancel₀ h.positive.ne'
    exact (h.norm_flow i j e).trans ((symm_at h.graph.symm i j).trans (h.norm_flow j i (Ne.symm e)).symm)

theorem Envelope.half (h : Envelope J μ) (i j : Fin n) (e : i≠j) :
    2*(∑ k,μ k)*flow (normalize μ) (lazyWalk (reflect J μ)) i j=J i j := by
  have hx := h.norm_flow i j e
  simp only [flow,of_apply,lazy_entry,ite_eq_right e,add_zero] at hx ⊢
  linarith only [hx]

#print axioms Envelope.nn
#print axioms Envelope.law
#print axioms Envelope.free
#print axioms Envelope.fill
#print axioms Envelope.norm_flow
#print axioms Envelope.rev
#print axioms Envelope.half
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {μ : Fin n → ℝ} {J : Weights n} {φ : ℝ}

def HasCuts (J : Weights n) (μ : Fin n → ℝ) (φ : ℝ) : Prop :=
  ∀ s,2*vol μ s≤∑ i,μ i → 2*φ*vol μ s≤variation J (marker s)

theorem normalized_vol (μ : Fin n → ℝ) (s : Finset (Fin n)) :
    vol (normalize μ) s=vol μ s/(∑ i,μ i) := by
  simp only [vol,normalize,←sum_div]

theorem Envelope.variation (h : Envelope J μ) (u : Fin n → ℝ) :
    (∑ i,μ i)*SparseTransfer.variation (flow (normalize μ) (reflect J μ)) u=
       SparseTransfer.variation J u := by
  simp only [SparseTransfer.variation,mul_sum,←mul_assoc]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases e : i=j
  · subst j; simp
  rw [h.norm_flow i j e]

theorem Envelope.expands (h : Envelope J μ) (hc : HasCuts J μ φ) :
    Expands (normalize μ) (reflect J μ) φ := by
  intro s hs
  rw [normalized_vol,div_le_iff₀ h.positive] at hs
  have hb := hc s (by linarith only [hs])
  apply le_of_mul_le_mul_left _ h.positive
  rw [h.variation,normalized_vol,mul_left_comm (∑ i,μ i),mul_div_cancel₀ _ h.positive.ne']
  exact hb

structure Piece (G : Weights n) (φ : ℝ) where
  sites : Finset (Fin n)
  cover : incident sites G
  J : Weights n
  μ : Fin n → ℝ
  paid : ∀ i j,J i j≤G i j
  env : Envelope J μ
  enough : ∀ i ∈ sites,deg G i≤μ i
  cuts : HasCuts J μ φ

noncomputable def Piece.cert {G : Weights n} {k : ℕ} (a : Piece G φ)
    (hφ : 0≤φ) (hu : φ≤1) (hk : (1-φ^2/4)^(2^k)≤1/10) : Certificate G k where
  sites := a.sites
  cover := a.cover
  p := normalize a.μ
  M := lazyWalk (reflect a.J a.μ)
  rev := lazy_reversible a.env.rev
  rate := 1-φ^2/4
  nn := by nlinarith
  mixes := conductance_mix a.env.rev hφ hu (a.env.expands a.cuts)
  power := hk
  volume := ∑ i,a.μ i
  vol_nn := a.env.positive.le
  enough := fun i hi => by
    rw [normalize,mul_div_cancel₀ _ a.env.positive.ne']
    exact a.enough i hi
  budget := fun i j e => (a.env.half i j e).le.trans (a.paid i j)

theorem cluster_assembly {ι : Type} [Fintype ι] {G H : ι → Weights n} {k : ℕ} {eps : ℝ}
    (hc : ∀ i,Piece (G i) φ) (hg : ∀ i,Graph (G i)) (hh : ∀ i,Graph (H i))
    (hφ : 0≤φ) (hu : φ≤1) (hk : (1-φ^2/4)^(2^k)≤1/10)
    (he : 0≤eps) (ha : ∀ i,approximates (G i) (H i) (eps/factor k)) (w : Wave n) :
    |energy (quantum (∑ i,H i)) w-energy (quantum (∑ i,G i)) w| ≤
       eps*energy (quantum (∑ i,G i)) w :=
  assemble (fun i => (hc i).cert hφ hu hk) hg hh he ha w

#print axioms normalized_vol
#print axioms Envelope.variation
#print axioms Envelope.expands
#print axioms cluster_assembly
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {φ : ℝ}

theorem bernoulli_reciprocal {x : ℝ} (hx : 0≤x) (hu : x≤1) (m : ℕ)
    (hm : 1≤(m : ℝ)*x) : (1-x)^m≤1/2 := by
  have hn := pow_nonneg (sub_nonneg.mpr hu) m
  have hb := one_add_mul_le_pow (show -2≤x by linarith) m
  have he : (1-x)^m*(1+x)^m≤1 := by
    rw [←mul_pow]
    exact pow_le_one₀ (mul_nonneg (sub_nonneg.mpr hu) (by linarith)) (by nlinarith)
  linarith only [he,mul_le_mul_of_nonneg_left (show 2≤(1+x)^m by linarith) hn]

theorem choose_length (hφ : 0<φ) (hu : φ≤1) :
    ∃ k : ℕ,(1-φ^2/4)^(2^k)≤1/10 ∧ (2:ℝ)^k*φ^2≤32 := by
  have hs : 0<φ^2 := by positivity
  have he : 1≤4/φ^2 := (le_div_iff₀ hs).mpr (by nlinarith)
  obtain ⟨l,hl,hb⟩ := exists_nat_pow_near he (show (1:ℝ)<2 by norm_num)
  refine ⟨l+1+2,?_,?_⟩
  · have hh : 1≤((2^(l+1):ℕ):ℝ)*(φ^2/4) := by
      push_cast
      have hm := (div_lt_iff₀ hs).mp hb
      linarith only [hm]
    have ha := bernoulli_reciprocal (by positivity) (by nlinarith : φ^2/4≤1) _ hh
    have ht := pow_le_pow_left₀ (pow_nonneg (show 0≤1-φ^2/4 by nlinarith) _) ha 4
    rw [pow_add (2:ℕ) (l+1) 2,pow_mul]
    exact ht.trans (by norm_num)
  · have hm := (le_div_iff₀ hs).mp hl
    rw [pow_add,pow_add]
    linarith only [hm]

theorem choose_factor (hφ : 0<φ) (hu : φ≤1) :
    ∃ k : ℕ,(1-φ^2/4)^(2^k)≤1/10 ∧ factor k*φ^2≤389 := by
  obtain ⟨k,h1,h2⟩ := choose_length hφ hu
  refine ⟨k,h1,?_⟩
  unfold factor
  nlinarith only [h2,show φ^2≤1 by nlinarith]

theorem uniform_rate {ι : Type} [Fintype ι] {G H : ι → Weights n} {eps : ℝ}
    (hc : ∀ i,Piece (G i) φ) (hg : ∀ i,Graph (G i)) (hh : ∀ i,Graph (H i))
    (hφ : 0<φ) (hu : φ≤1) (he : 0≤eps)
    (ha : ∀ i,approximates (G i) (H i) (eps*φ^2/389)) (w : Wave n) :
    |energy (quantum (∑ i,H i)) w-energy (quantum (∑ i,G i)) w| ≤
       eps*energy (quantum (∑ i,G i)) w := by
  obtain ⟨k,hk,hf⟩ := choose_factor hφ hu
  apply cluster_assembly hc hg hh hφ.le hu hk he _ w
  intro i v
  apply (ha i v).trans
  have hs : 0≤scalar (G i) v :=
    sum_nonneg fun j _ => sum_nonneg fun l _ => mul_nonneg ((hg i).nn _ _) (sq_nonneg _)
  apply mul_le_mul_of_nonneg_right _ hs
  apply (le_div_iff₀ (show 0<factor k by unfold factor; positivity)).mpr
  linarith only [mul_le_mul_of_nonneg_left hf he]

#print axioms bernoulli_reciprocal
#print axioms choose_length
#print axioms choose_factor
#print axioms uniform_rate
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {ι : Type} [LinearOrder ι]

noncomputable def group (a : Fin n → ι) (b : ι) := univ.filter fun i => a i=b
noncomputable def pieceGraph (G : Weights n) (a : Fin n → ι) (b : ι) : Weights n :=
    Matrix.of fun i j => if min (a i) (a j)=b then G i j else 0
noncomputable def induced (G : Weights n) (a : Fin n → ι) (b : ι) : Weights n :=
    Matrix.of fun i j => if a i=b ∧ a j=b then G i j else 0
noncomputable def groupWeight (G : Weights n) (a : Fin n → ι) (b : ι) (i : Fin n) :=
    if a i=b then deg G i else 0

variable {G : Weights n} (hg : Graph G) (a : Fin n → ι) (b : ι)

include hg in
theorem piece_graph : Graph (pieceGraph G a b) := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [pieceGraph,Matrix.transpose_apply,of_apply,min_comm (a j),symm_at hg.symm j i]
  · intro i j
    simp only [pieceGraph,of_apply]
    split
    · exact hg.nn _ _
    · exact le_rfl
  · intro i
    simp [pieceGraph,hg.loop]

include hg in
theorem induced_graph : Graph (induced G a b) := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [induced,Matrix.transpose_apply,of_apply,and_comm,symm_at hg.symm j i]
  · intro i j
    simp only [induced,of_apply]
    split
    · exact hg.nn _ _
    · exact le_rfl
  · intro i
    simp [induced,hg.loop]

theorem assigned_incident : incident (group a b) (pieceGraph G a b) := by
  intro i j h
  have hm : min (a i) (a j)=b := by
    by_contra hh
    simp [pieceGraph,hh] at h
  simp only [group,mem_filter,mem_univ,true_and]
  rcases le_total (a i) (a j) with he|he
  · exact Or.inl ((min_eq_left he).symm.trans hm)
  · exact Or.inr ((min_eq_right he).symm.trans hm)

include hg in
theorem induced_paid (i j : Fin n) : induced G a b i j ≤ pieceGraph G a b i j := by
  by_cases h : a i=b ∧ a j=b
  · simp [induced,pieceGraph,h.1,h.2]
  simp only [induced,of_apply,ite_eq_right h]
  exact (piece_graph hg a b).nn i j

include hg in
theorem induced_degree (i : Fin n) : deg (induced G a b) i≤groupWeight G a b i := by
  by_cases he : a i=b
  · simp only [groupWeight,ite_eq_left he,deg]
    refine sum_le_sum fun j _ => ?_
    simp only [induced,of_apply]
    split
    · exact le_rfl
    · exact hg.nn i j
  simp [deg,induced,groupWeight,he]

include hg in
theorem assigned_enough (i : Fin n) (hi : i ∈ group a b) :
    deg (pieceGraph G a b) i≤groupWeight G a b i := by
  simp only [groupWeight,ite_eq_left (mem_filter.mp hi).2,deg]
  refine sum_le_sum fun j _ => ?_
  simp only [pieceGraph,of_apply]
  split
  · exact le_rfl
  · exact hg.nn i j

theorem piece_sum [Fintype ι] : (∑ b,pieceGraph G a b)=G := by
  ext i j
  simp [Matrix.sum_apply,pieceGraph]

#print axioms piece_graph
#print axioms induced_graph
#print axioms assigned_incident
#print axioms induced_paid
#print axioms induced_degree
#print axioms assigned_enough
#print axioms piece_sum
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {ι : Type} [LinearOrder ι] {G : Weights n} {φ : ℝ}

structure Clusters (G : Weights n) (a : Fin n → ι) (φ : ℝ) : Prop where
  positive : ∀ b,0<∑ i,groupWeight G a b i
  boundary : ∀ b,HasCuts (induced G a b) (groupWeight G a b) φ

noncomputable def Clusters.piece {a : Fin n → ι} (c : Clusters G a φ)
    (hg : Graph G) (b : ι) : Piece (pieceGraph G a b) φ where
  sites := group a b
  cover := assigned_incident a b
  J := induced G a b
  μ := groupWeight G a b
  paid := induced_paid hg a b
  env := ⟨induced_graph hg a b,induced_degree hg a b,c.positive b⟩
  enough := assigned_enough hg a b
  cuts := c.boundary b

theorem cluster_transfer [Fintype ι] {a : Fin n → ι} {H : ι → Weights n} {eps : ℝ}
    (hg : Graph G) (c : Clusters G a φ) (hh : ∀ b,Graph (H b))
    (hφ : 0<φ) (hu : φ≤1) (he : 0≤eps)
    (ha : ∀ b,approximates (pieceGraph G a b) (H b) (eps*φ^2/389)) (w : Wave n) :
    |energy (quantum (∑ b,H b)) w-energy (quantum G) w| ≤ eps*energy (quantum G) w := by
  have h := uniform_rate (c.piece hg) (piece_graph hg a) hh hφ hu he ha w
  rw [piece_sum] at h
  exact h

theorem one_cluster {eps : ℝ} {H : Weights n} (hg : Graph G) (hh : Graph H)
    (hp : 0<∑ i,deg G i) (hc : HasCuts G (deg G) φ)
    (hφ : 0<φ) (hu : φ≤1) (he : 0≤eps)
    (ha : approximates G H (eps*φ^2/389)) (w : Wave n) :
    |energy (quantum H) w-energy (quantum G) w| ≤ eps*energy (quantum G) w := by
  have h : Piece G φ := ⟨univ,fun i _ _ => Or.inl (mem_univ i),G,deg G,
    fun _ _ => le_rfl,⟨hg,fun _ => le_rfl,hp⟩,fun _ _ => le_rfl,hc⟩
  simpa using uniform_rate (fun _ : Unit => h) (fun _ => hg) (fun _ => hh) hφ hu he (fun _ => ha) w

#print axioms cluster_transfer
#print axioms one_cluster
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {A B C D : Finset (Fin n)}

noncomputable def links (G : Weights n) (A B : Finset (Fin n)) :=
    ∑ i ∈ A,∑ j ∈ B,G i j
noncomputable def boundary (G : Weights n) (A : Finset (Fin n)) := links G A Aᶜ

theorem links_symm (h : Graph G) (A B : Finset (Fin n)) :
    links G A B=links G B A := by
  rw [links,links,Finset.sum_comm (f := fun i j => G i j)]
  exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => symm_at h.symm _ _

theorem links_nn (h : Graph G) (A B : Finset (Fin n)) : 0≤links G A B :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => h.nn i j

theorem links_mono (h : Graph G) (ha : A ⊆ C) (hb : B ⊆ D) :
    links G A B≤links G C D := by
  apply le_trans (b := links G C B)
  · exact sum_le_sum_of_subset_of_nonneg ha (fun i _ _ => sum_nonneg fun j _ => h.nn i j)
  exact sum_le_sum fun i _ => sum_le_sum_of_subset_of_nonneg hb fun j _ _ => h.nn i j

theorem links_add (G : Weights n) (hc : Disjoint A B) (C : Finset (Fin n)) :
    links G (A∪B) C=links G A C+links G B C := sum_union hc

theorem links_split (G : Weights n) (ha : A ⊆ C) (B : Finset (Fin n)) :
    links G (C\A) B+links G A B=links G C B := sum_sdiff ha

theorem links_parts (G : Weights n) (ha : A ⊆ C) (B : Finset (Fin n)) :
    links G B (C\A)+links G B A=links G B C := by
  unfold links
  rw [←sum_add_distrib]
  exact sum_congr rfl fun _ _ => sum_sdiff ha

theorem boundary_split (G : Weights n) (h : A ⊆ C) :
    boundary G A=links G A (C\A)+links G A Cᶜ := by
  have he : Aᶜ\Cᶜ=C\A := by ext; simp [and_comm]
  have hh := links_parts G (show Cᶜ ⊆ Aᶜ by exact compl_le_compl h) A
  rwa [he,eq_comm] at hh

theorem volume_split (μ : Fin n → ℝ) (h : A ⊆ C) : vol μ (C\A)+vol μ A=vol μ C := sum_sdiff h

theorem vol_pos {μ : Fin n → ℝ} (hm : ∀ i,0<μ i) (h : A.Nonempty) : 0<vol μ A :=
    sum_pos (fun i _ => hm i) h

theorem vol_nn (hg : Graph G) (A : Finset (Fin n)) : 0≤vol (deg G) A :=
    sum_nonneg fun i _ => degree_nonneg hg i

theorem links_marker (G : Weights n) (A B : Finset (Fin n)) :
    links G A B=∑ i,∑ j,if i∈A ∧ j∈B then G i j else 0 := by
  simp only [links,ite_and,sum_ite_irrel,sum_const_zero,sum_ite_mem,univ_inter]

theorem variation_boundary (hg : Graph G) (A : Finset (Fin n)) :
    variation G (marker A)=2*boundary G A := by
  have he (i j : Fin n) : G i j*|marker A i-marker A j|=
      (if i∈A ∧ j∈Aᶜ then G i j else 0)+(if i∈Aᶜ ∧ j∈A then G i j else 0) := by
    by_cases hi : i∈A <;> by_cases hj : j∈A <;> simp [marker,hi,hj]
  rw [variation,boundary,two_mul,links_symm hg A Aᶜ]
  conv_rhs => lhs; rw [links_symm hg Aᶜ A]
  simp only [he,sum_add_distrib,links_marker]

#print axioms links_symm
#print axioms links_nn
#print axioms links_mono
#print axioms links_add
#print axioms links_split
#print axioms links_parts
#print axioms boundary_split
#print axioms volume_split
#print axioms vol_pos
#print axioms vol_nn
#print axioms links_marker
#print axioms variation_boundary
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t : ℝ} {A C X : Finset (Fin n)}

def Small (G : Weights n) (t : ℝ) (X : Finset (Fin n)) : Prop :=
    X.Nonempty ∧ boundary G X≤t*vol (deg G) X

structure Packing (G : Weights n) (t : ℝ) (C : Fin r → Finset (Fin n)) : Prop where
  low : ∀ b,Small G t (C b)
  separate : ∀ b c,b≠c → Disjoint (C b) (C c)

def Packs (G : Weights n) (t : ℝ) (r : ℕ) : Prop :=
    ∃ C : Fin r → Finset (Fin n),Packing G t C

def Stable (G : Weights n) (t : ℝ) (C : Finset (Fin n)) : Prop :=
    ∀ Y ⊆ C,boundary G C-t*vol (deg G) C ≤ boundary G Y-t*vol (deg G) Y

theorem small_stable (h : Small G t A) :
    ∃ C ⊆ A,Small G t C ∧ Stable G t C := by
  let S := A.powerset.filter fun X => X.Nonempty
  have ha : A ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),h.1⟩
  let f (X) := boundary G X-t*vol (deg G) X
  obtain ⟨C,hc,hm⟩ := exists_min_image S f ⟨A,ha⟩
  obtain ⟨hs,hn⟩ := mem_filter.mp hc
  have hs' := mem_powerset.mp hs
  have he : f C≤0 := (hm A ha).trans (sub_nonpos.mpr h.2)
  refine ⟨C,hs',⟨hn,sub_nonpos.mp he⟩,?_⟩
  intro Y hy
  by_cases hp : Y.Nonempty
  · exact hm _ (mem_filter.mpr ⟨mem_powerset.mpr (hy.trans hs'),hp⟩)
  rw [not_nonempty_iff_eq_empty.mp hp]
  simpa [boundary,links,vol] using (show boundary G C-t*vol (deg G) C≤0 from he)

theorem stable_packing (h : Packs G t r) :
    ∃ C : Fin r → Finset (Fin n),Packing G t C ∧ ∀ i,Stable G t (C i) := by
  obtain ⟨A,ha⟩ := h
  choose C hs hl he using fun i => small_stable (ha.low i)
  exact ⟨C,⟨hl,fun i j h => (ha.separate i j h).mono (hs i) (hs j)⟩,he⟩

theorem core_escape (hg : Graph G) (hc : Stable G t C) (h : X ⊆ C) :
    links G X Cᶜ ≤ links G X (C\X)+t*vol (deg G) X := by
  have h0 := hc (C\X) sdiff_subset
  rw [boundary_split G (show C\X ⊆ C from sdiff_subset),
    show C\(C\X)=X by ext; simp; grind,links_symm hg (C\X) X] at h0
  unfold boundary at h0
  linarith only [h0,links_split G h Cᶜ,congrArg (fun x => t*x) (volume_split (deg G) h)]

theorem core_in_cluster (hg : Graph G) (hc : Stable G t C) (h : C ⊆ A)
     :
    links G (X∩C) Cᶜ ≤ links G X (A\X)+t*vol (deg G) (X∩C) := by
  refine (core_escape hg hc inter_subset_right).trans (add_le_add ?_ le_rfl)
  exact links_mono hg inter_subset_left (by grind)

#print axioms small_stable
#print axioms stable_packing
#print axioms core_escape
#print axioms core_in_cluster
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t : ℝ}
    {C : Fin r → Finset (Fin n)} {a : Fin n → Fin r} {b : Fin r}

def Holds (C : Fin r → Finset (Fin n)) (a : Fin n → Fin r) : Prop :=
    ∀ b,C b ⊆ group a b

theorem mem_group (a : Fin n → Fin r) (b : Fin r) (i : Fin n) :
    i ∈ group a b ↔ a i=b := by simp [group]

theorem group_sep (a : Fin n → Fin r) {b c : Fin r} (he : b≠c) :
    Disjoint (group a b) (group a c) := by
  rw [disjoint_left]
  intro i hi hj
  exact he (((mem_group a _ i).mp hi).symm.trans ((mem_group a _ i).mp hj))

noncomputable def stays (G : Weights n) (a : Fin n → Fin r) :=
    ∑ i,∑ j,if a i=a j then G i j else 0

def Best (G : Weights n) (C : Fin r → Finset (Fin n)) (a : Fin n → Fin r) : Prop :=
    Holds C a ∧ ∀ b,Holds C b → stays G b≤stays G a

theorem best_exists (hp : Packing G t C) (hr : 0<r) :
    ∃ a,Best G C a := by
  classical
  have hf (i : Fin n) : ∃ c : Fin r,∀ d,i ∈ C d → c=d := by
    by_cases he : ∃ c,i ∈ C c
    · obtain ⟨c,hc⟩ := he
      refine ⟨c,fun d hd => ?_⟩
      by_contra e
      exact disjoint_left.mp (hp.separate _ _ e) hc hd
    · exact ⟨⟨0,hr⟩,fun d hd => (he ⟨d,hd⟩).elim⟩
  choose f hf' using hf
  have hh : Holds C f := fun c i hi => (mem_group f c i).mpr (hf' i c hi)
  let S := univ.filter (Holds C)
  have hm (u : Fin n → Fin r) : u ∈ S ↔ Holds C u := by simp [S]
  obtain ⟨a,ha,hs⟩ := exists_max_image S (stays G) ⟨f,(hm f).mpr hh⟩
  exact ⟨a,(hm a).mp ha,fun b hb => hs _ ((hm b).mpr hb)⟩

def move (a : Fin n → Fin r) (Y : Finset (Fin n)) (c : Fin r) (i : Fin n) :=
    if i ∈ Y then c else a i

theorem free_move (h : Holds C a) {Y : Finset (Fin n)}
    (hy : Y ⊆ group a b\C b) (c : Fin r) : Holds C (move a Y c) := by
  intro d i hi
  have he := (mem_group _ d i).mp (h d hi)
  have hn : i ∉ Y := by
    intro hx
    obtain ⟨hm,h0⟩ := mem_sdiff.mp (hy hx)
    have hh := (mem_group a b i).mp hm
    exact h0 (he.symm.trans hh ▸ hi)
  rw [mem_group,move,ite_eq_right hn,he]

theorem moved_label {Y : Finset (Fin n)} (hy : Y ⊆ group a b)
    (i : Fin n) : move a Y b i=a i := by
  by_cases hi : i ∈ Y
  · simp [move,hi,(mem_group a b i).mp (hy hi)]
  simp [move,hi]

#print axioms mem_group
#print axioms group_sep
#print axioms best_exists
#print axioms free_move
#print axioms moved_label
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n}
    {C : Fin r → Finset (Fin n)} {a : Fin n → Fin r} {b : Fin r}
    {Y : Finset (Fin n)}

noncomputable def fixedPart (G : Weights n) (a : Fin n → Fin r) (Y : Finset (Fin n)) :=
    ∑ i,∑ j,if (i∈Y ∧ j∈Y) ∨ (i∉Y ∧ j∉Y ∧ a i=a j) then G i j else 0

theorem move_price (hg : Graph G) (a : Fin n → Fin r) (Y : Finset (Fin n)) (c : Fin r) :
    stays G (move a Y c)=fixedPart G a Y +2*links G Y (group a c\Y) := by
  have he (i j : Fin n) :
      (if move a Y c i=move a Y c j then G i j else 0)=
      (if (i∈Y ∧ j∈Y) ∨ (i∉Y ∧ j∉Y ∧ a i=a j) then G i j else 0)+
      (if i∈Y ∧ j∈group a c\Y then G i j else 0)+
      (if i∈group a c\Y ∧ j∈Y then G i j else 0) := by
    by_cases hi : i∈Y <;> by_cases hj : j∈Y <;> simp [move,mem_group,hi,hj,eq_comm]
  simp only [stays,he,sum_add_distrib,←links_marker,fixedPart]
  rw [links_symm hg (group a c\Y) Y]
  ring

theorem free_edges (hg : Graph G) (hb : Best G C a)
    (hy : Y ⊆ group a b\C b) (c : Fin r) :
    links G Y (group a c\Y)≤links G Y (group a b\Y) := by
  have he := hb.2 _ (free_move hb.1 hy c)
  rw [move_price hg] at he
  have hh := move_price hg a Y b
  rw [show move a Y b=a from funext (moved_label (hy.trans sdiff_subset))] at hh
  linarith only [he,hh]

theorem sum_groups (G : Weights n) (a : Fin n → Fin r) (Y : Finset (Fin n)) :
    (∑ c,links G Y (group a c\Y))=boundary G Y := by
  have he (c : Fin r) : group a c\Y=Yᶜ.filter fun i => a i=c := by
    ext; simp [group,and_comm]
  simp only [boundary,links,he]
  rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_fiberwise _ a (G i)

theorem free_bound (hg : Graph G) (hb : Best G C a) (hy : Y ⊆ group a b\C b) :
    boundary G Y ≤ r*links G Y (group a b\Y) := by
  rw [←sum_groups G a Y]
  have he := sum_le_sum (s := univ) fun c _ => free_edges hg hb hy c
  simpa using he

#print axioms move_price
#print axioms free_edges
#print axioms sum_groups
#print axioms free_bound
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t : ℝ}
    {C : Fin r → Finset (Fin n)} {a : Fin n → Fin r} {b : Fin r}
    {A X Z : Finset (Fin n)}

theorem escape_bound (hg : Graph G) (hc : Stable G t Z) (hz : Z ⊆ A)
    (X : Finset (Fin n)) :
    boundary G (X∩Z)≤2*links G X (A\X)+t*vol (deg G) (X∩Z) := by
  rw [boundary_split G (show X∩Z ⊆ Z from inter_subset_right)]
  have hu := links_mono hg (show X∩Z ⊆ X from inter_subset_left) (show Z\(X∩Z) ⊆ A\X by grind)
  linarith only [hu,core_in_cluster (X := X) hg hc hz]

theorem join_bound (hg : Graph G) (hc : Stable G t Z) (hz : Z ⊆ A) (hx : X ⊆ A) :
    links G (X\Z) (A\(X\Z)) ≤ 2*links G X (A\X)+t*vol (deg G) (X∩Z) := by
  have he := links_parts G (show X∩Z ⊆ A\(X\Z) by grind) (X\Z)
  rw [show (A\(X\Z))\(X∩Z)=A\X by grind,links_symm hg (X\Z) (X∩Z)] at he
  have h1 := links_mono hg (show X\Z ⊆ X from sdiff_subset) (Subset.refl (A\X))
  have h2 := links_mono hg (Subset.refl (X∩Z)) (show X\Z ⊆ Zᶜ from fun _ hh => mem_compl.mpr (mem_sdiff.mp hh).2)
  linarith only [he,h1,h2,core_in_cluster (X := X) hg hc hz]

theorem boundary_union (hg : Graph G) (X Z : Finset (Fin n)) :
    boundary G X ≤ boundary G (X\Z)+boundary G (X∩Z) := by
  have he := links_split G (show X∩Z ⊆ X from inter_subset_left) Xᶜ
  rw [show X\(X∩Z)=X\Z by grind] at he
  rw [boundary,←he,boundary,boundary]
  exact add_le_add (links_mono hg (Subset.refl _) (compl_le_compl sdiff_subset))
    (links_mono hg (Subset.refl _) (compl_le_compl inter_subset_left))

theorem total_escape (hg : Graph G) (hb : Best G C a) (hc : Stable G t (C b))
    (hx : X ⊆ group a b) :
    boundary G X ≤ 2*r*(2*links G X (group a b\X)+t*vol (deg G) (X∩C b)) := by
  have hm := free_bound hg hb (show X\C b ⊆ group a b\C b by grind)
  have hu := hm.trans (mul_le_mul_of_nonneg_left (join_bound hg hc (hb.1 b) hx) (Nat.cast_nonneg r))
  have hv := escape_bound hg hc (hb.1 b) X
  have hn : (1:ℝ)≤r := by exact_mod_cast Nat.succ_le_of_lt (Fin.pos b)
  have hw := mul_le_mul_of_nonneg_right hn ((links_nn hg _ _).trans hv)
  apply (boundary_union hg X (C b)).trans
  linarith only [hu,hv,hw]

#print axioms escape_bound
#print axioms join_bound
#print axioms boundary_union
#print axioms total_escape
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t u φ : ℝ}
    {C : Fin r → Finset (Fin n)} {a : Fin n → Fin r} {b : Fin r}
    {A X Y : Finset (Fin n)}

theorem small_lift (hg : Graph G) (ht : t≤u) (h : Small G t X) : Small G u X :=
    ⟨h.1,h.2.trans (mul_le_mul_of_nonneg_right ht (vol_nn hg X))⟩

theorem extract_side (hg : Graph G) (hb : Best G C a) (hc : Stable G t (C b))
    (ht : 0≤t) (hφ : 0≤φ) (hx : X ⊆ group a b) (hn : X.Nonempty)
    (hw : links G X (group a b\X)≤φ*vol (deg G) X) :
    ∃ Y ⊆ X,Small G (t+4*r*φ) Y := by
  rcases le_or_gt (2*r*vol (deg G) (X∩C b)) (vol (deg G) X) with he|he
  · refine ⟨X,Subset.refl _,hn,?_⟩
    linarith only [total_escape hg hb hc hx,mul_le_mul_of_nonneg_left he ht,
      mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg r)]
  · have hy : (X∩C b).Nonempty := by
      by_contra h0
      have hm := vol_nn hg X
      rw [not_nonempty_iff_eq_empty.mp h0,show vol (deg G) ∅=0 by simp [vol],mul_zero] at he
      exact (not_lt_of_ge hm) he
    refine ⟨X∩C b,inter_subset_left,hy,?_⟩
    linarith only [escape_bound hg hc (hb.1 b) X,hw,mul_le_mul_of_nonneg_left he.le hφ]

theorem add_core (hp : Packing G u C) (h : Small G u X)
    (hd : ∀ i,Disjoint X (C i)) : Packs G u (r+1) := by
  let D : Fin (r+1) → Finset (Fin n) := Fin.cons X C
  refine ⟨D,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact h
    | succ i => exact hp.low i
  · intro i j hij
    cases i using Fin.cases with
    | zero =>
      cases j using Fin.cases with
      | zero => exact (hij rfl).elim
      | succ j => exact hd j
    | succ i =>
      cases j using Fin.cases with
      | zero => exact (hd i).symm
      | succ j => exact hp.separate i j (fun he => hij (congrArg Fin.succ he))

theorem split_packing (hg : Graph G) (ha : Holds C a)
    (hp : Packing G t C) (ht : t≤u) (hx : X ⊆ group a b) (hy : Y ⊆ group a b)
    (hd : Disjoint X Y) (h1 : Small G u X) (h2 : Small G u Y) :
    Packs G u (r+1) := by
  let D (i) := if i=b then Y else C i
  have hm (i) : D i ⊆ group a i := by
    by_cases hi : i=b
    · subst i; simpa [D] using hy
    simpa [D,hi] using ha i
  have hs (i) : Small G u (D i) := by
    by_cases hi : i=b
    · simpa [D,hi] using h2
    simpa [D,hi] using small_lift hg ht (hp.low i)
  apply add_core (C := D) ⟨hs,fun i j he => (group_sep a he).mono (hm i) (hm j)⟩ h1
  intro i
  by_cases hi : i=b
  · simpa [D,hi] using hd
  exact (group_sep a (Ne.symm hi)).mono hx (hm i)

#print axioms small_lift
#print axioms extract_side
#print axioms add_core
#print axioms split_packing
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t φ : ℝ}
    {C : Fin r → Finset (Fin n)} {a : Fin n → Fin r} {b : Fin r}
    {X : Finset (Fin n)}

theorem core_cut (hg : Graph G) (hb : Best G C a) (hc : Stable G t (C b))
    (hp : Packing G t C) (ht : 0≤t) (hφ : 0≤φ)
    (hn : ¬Packs G (t+4*r*φ) (r+1)) (hx : X ⊆ group a b)
    (hw : 2*vol (deg G) X≤vol (deg G) (group a b)) :
    φ*vol (deg G) X≤links G X (group a b\X) := by
  by_contra! hle
  let Y := group a b\X
  have he : vol (deg G) X≤vol (deg G) Y := by
    unfold Y
    linarith only [hw,volume_split (deg G) hx]
  have h1 : 0<vol (deg G) X :=
    pos_of_mul_pos_right ((links_nn hg _ _).trans_lt hle) hφ
  have h2 : 0<vol (deg G) Y := h1.trans_le he
  have hm (A : Finset (Fin n)) (ha : 0<vol (deg G) A) : A.Nonempty := by
    by_contra hs
    simp [vol,not_nonempty_iff_eq_empty.mp hs] at ha
  have hy : Y ⊆ group a b := sdiff_subset
  have hz : links G Y (group a b\Y)≤φ*vol (deg G) Y := by
    rw [show group a b\Y=X by unfold Y; grind,links_symm hg Y X]
    exact hle.le.trans (mul_le_mul_of_nonneg_left he hφ)
  obtain ⟨U,hu,hu'⟩ := extract_side hg hb hc ht hφ hx (hm X h1) hle.le
  obtain ⟨V,hv,hv'⟩ := extract_side hg hb hc ht hφ hy (hm Y h2) hz
  have hd : Disjoint X Y := disjoint_left.mpr fun i hi h => (mem_sdiff.mp h).2 hi
  exact hn (split_packing hg hb.1 hp (le_add_of_nonneg_right (by positivity))
    (hu.trans hx) (hv.trans hy) (hd.mono hu hv) hu' hv')

theorem group_vol (G : Weights n) (a : Fin n → Fin r) (b : Fin r) :
    (∑ i,groupWeight G a b i)=vol (deg G) (group a b) := by
  simp only [vol,group,groupWeight,sum_filter]

theorem part_vol (G : Weights n) (a : Fin n → Fin r) (b : Fin r) (S : Finset (Fin n)) :
    vol (groupWeight G a b) S=vol (deg G) (S∩group a b) := by
  have he : S∩group a b=S.filter fun i => a i=b := by ext; simp [group]
  simp only [vol,groupWeight,he,sum_filter]

theorem induced_boundary (G : Weights n) (a : Fin n → Fin r) (b : Fin r)
    (S : Finset (Fin n)) :
    boundary (induced G a b) S=links G (S∩group a b) (group a b\(S∩group a b)) := by
  rw [boundary,links_marker,links_marker]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [mem_group,mem_inter,mem_sdiff,mem_compl,induced,of_apply]
  split_ifs <;> grind

theorem core_clusters (hg : Graph G) (hd : ∀ i,0<deg G i) (hb : Best G C a)
    (hc : ∀ i,Stable G t (C i)) (hp : Packing G t C) (ht : 0≤t) (hφ : 0≤φ)
    (hn : ¬Packs G (t+4*r*φ) (r+1)) : Clusters G a φ := by
  constructor
  · intro b
    rw [group_vol]
    exact vol_pos hd ((hp.low b).1.mono (hb.1 b))
  · intro b S hS
    rw [part_vol,group_vol] at hS
    rw [part_vol,variation_boundary (induced_graph hg _ _),induced_boundary,mul_assoc]
    exact mul_le_mul_of_nonneg_left (core_cut hg hb (hc b) hp ht hφ hn inter_subset_right hS)
      (by norm_num)

#print axioms core_cut
#print axioms group_vol
#print axioms part_vol
#print axioms induced_boundary
#print axioms core_clusters
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n k : ℕ} {G : Weights n} {φ : ℝ}

noncomputable def limitCut (φ : ℝ) (r : ℕ) : ℝ := 2*r*((r:ℝ)-1)*φ

theorem limit_step (φ : ℝ) (r : ℕ) :
    limitCut φ (r+1)=limitCut φ r+4*r*φ := by
  unfold limitCut
  push_cast
  ring

theorem packing_start (hn : 0<n) (G : Weights n) (φ : ℝ) :
    Packs G (limitCut φ 1) 1 := by
  refine ⟨fun _ => univ,?_,?_⟩
  · intro b
    refine ⟨⟨⟨0,hn⟩,mem_univ _⟩,?_⟩
    simp [limitCut,boundary,links]
  · intro b c he
    exact (he (Subsingleton.elim _ _)).elim

theorem packing_limit (hn : 0<n) (hk : 1≤k)
    (h : ¬Packs G (limitCut φ (k+1)) (k+1)) :
    ∃ r,1≤r ∧ r≤k ∧ Packs G (limitCut φ r) r ∧ ¬Packs G (limitCut φ (r+1)) (r+1) := by
  classical
  let P r := 1≤r ∧ Packs G (limitCut φ r) r
  let r := Nat.findGreatest P k
  have hs : P r := Nat.findGreatest_spec hk ⟨le_rfl,packing_start hn G φ⟩
  have hu : r≤k := Nat.findGreatest_le k
  refine ⟨r,hs.1,hu,hs.2,?_⟩
  rcases hu.eq_or_lt with he|he
  · rw [he]
    exact h
  intro hh
  exact Nat.findGreatest_is_greatest (P := P) (show r<r+1 by omega) he ⟨by omega,hh⟩

theorem partition_exists (hg : Graph G) (hd : ∀ i,0<deg G i)
    (hn : 0<n) (hk : 1≤k) (hφ : 0≤φ) (h : ¬Packs G (limitCut φ (k+1)) (k+1)) :
    ∃ r,1≤r ∧ r≤k ∧ ∃ a : Fin n → Fin r,Clusters G a φ := by
  obtain ⟨r,hr,hu,hp,hq⟩ := packing_limit hn hk h
  obtain ⟨C,hc,hs⟩ := stable_packing hp
  obtain ⟨a,ha⟩ := best_exists hc hr
  rw [limit_step] at hq
  have ht : 0≤limitCut φ r := by
    have he : (1:ℝ)≤r := by exact_mod_cast hr
    have : 0≤(r:ℝ)-1 := sub_nonneg.mpr he
    unfold limitCut
    positivity
  exact ⟨r,hr,hu,a,core_clusters hg hd ha hs hc ht hφ hq⟩

theorem partition_transfer (hg : Graph G) (hd : ∀ i,0<deg G i)
    (hn : 0<n) (hk : 1≤k) (hφ : 0<φ) (hu : φ≤1)
    (h : ¬Packs G (limitCut φ (k+1)) (k+1)) :
    ∃ r,1≤r ∧ r≤k ∧ ∃ a : Fin n → Fin r,
      Clusters G a φ ∧ ∀ (H : Fin r → Weights n) (eps : ℝ),0≤eps →
      (∀ b,Graph (H b)) → (∀ b,approximates (pieceGraph G a b) (H b) (eps*φ^2/389)) →
      ∀ w : Wave n,|energy (quantum (∑ b,H b)) w-energy (quantum G) w| ≤
          eps*energy (quantum G) w := by
  obtain ⟨r,hr,hr',a,hc⟩ := partition_exists hg hd hn hk hφ.le h
  exact ⟨r,hr,hr',a,hc,fun _ _ he hh ha => cluster_transfer hg hc hh hφ hu he ha⟩

#print axioms limit_step
#print axioms packing_start
#print axioms packing_limit
#print axioms partition_exists
#print axioms partition_transfer
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t : ℝ}
    {C : Fin r → Finset (Fin n)}

noncomputable def synth (U : Fin r → Fin n → ℝ) (x : Fin r → ℝ) (i : Fin n) :=
    ∑ b,x b*U b i

/-- Lower bound on the r-th normalized eigenvalue in max-min form.
A basis is supplied as a list of r trial functions, tested for independence
by strict positivity of the weighted quadratic form on nonzero coefficients. -/
def GapAt (G : Weights n) (r : ℕ) (δ : ℝ) : Prop :=
    ∀ U : Fin r → Fin n → ℝ,
      (∀ x,x≠0 → 0<mass (deg G) (synth U x)) →
      ∃ x,x≠0 ∧ 2*δ*mass (deg G) (synth U x)≤scalar G (synth U x)

noncomputable def trials (C : Fin r → Finset (Fin n)) := fun b => marker (C b)

theorem trial_on (hp : Packing G t C) (x : Fin r → ℝ) (b : Fin r)
    (i : Fin n) (hi : i∈C b) : synth (trials C) x i=x b := by
  rw [synth,sum_eq_single b]
  · simp [trials,marker,hi]
  · intro c _ he
    have hh := disjoint_left.mp (hp.separate b c (Ne.symm he)) hi
    simp [trials,marker,hh]
  · simp

theorem trial_off (C : Fin r → Finset (Fin n)) (x : Fin r → ℝ) (i : Fin n)
    (hi : ¬∃ b,i∈C b) : synth (trials C) x i=0 := by
  have hn (b) : i∉C b := fun h => hi ⟨b,h⟩
  simp [synth,trials,marker,hn]

theorem trial_square (hp : Packing G t C) (x : Fin r → ℝ) (i : Fin n) :
    (synth (trials C) x i)^2=∑ b,(x b)^2*marker (C b) i := by
  by_cases he : ∃ b,i∈C b
  · obtain ⟨b,hb⟩ := he
    rw [trial_on hp x b i hb]
    exact (trial_on hp (fun j => (x j)^2) b i hb).symm
  rw [trial_off C x i he,zero_pow (by decide : (2:ℕ)≠0)]
  exact (trial_off C (fun j => (x j)^2) i he).symm

theorem trial_mass (hp : Packing G t C) (x : Fin r → ℝ) :
    mass (deg G) (synth (trials C) x)=∑ b,(x b)^2*vol (deg G) (C b) := by
  simp only [mass,trial_square hp,←marker_moment,moment,mul_sum]
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem trial_independent (hp : Packing G t C) (hd : ∀ i,0<deg G i)
    (x : Fin r → ℝ) (hx : x≠0) : 0<mass (deg G) (synth (trials C) x) := by
  obtain ⟨b,hb⟩ : ∃ b,x b≠0 := by
    by_contra! he
    exact hx (funext he)
  rw [trial_mass hp]
  exact sum_pos' (fun j _ => mul_nonneg (sq_nonneg (x j)) (vol_pos hd (hp.low j).1).le)
    ⟨b,mem_univ _,mul_pos (sq_pos_of_ne_zero hb) (vol_pos hd (hp.low b).1)⟩

#print axioms trial_on
#print axioms trial_off
#print axioms trial_square
#print axioms trial_mass
#print axioms trial_independent
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n r : ℕ} {G : Weights n} {t δ : ℝ} {C : Fin r → Finset (Fin n)}

theorem trial_edge (hp : Packing G t C) (x : Fin r → ℝ) (i j : Fin n) :
    (synth (trials C) x i-synth (trials C) x j)^2 ≤
      2*∑ b,(x b)^2*|marker (C b) i-marker (C b) j| := by
  by_cases he : ∃ b,i∈C b ∧ j∈C b
  · obtain ⟨b,hi,hj⟩ := he
    rw [trial_on hp x b i hi,trial_on hp x b j hj,sub_self,zero_pow (by decide : (2:ℕ)≠0)]
    exact mul_nonneg (by norm_num) (sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _))
  have em (b) : |marker (C b) i-marker (C b) j|=marker (C b) i+marker (C b) j := by
    have hn : i∈C b → j∉C b := fun h1 h2 => he ⟨b,h1,h2⟩
    by_cases hi : i∈C b
    · simp [marker,hi,hn hi]
    by_cases hj : j∈C b <;> simp [marker,hi,hj]
  simp only [em,mul_add,sum_add_distrib,←trial_square hp]
  nlinarith only [sq_nonneg (synth (trials C) x i+synth (trials C) x j)]

theorem trial_energy (hg : Graph G) (hp : Packing G t C) (x : Fin r → ℝ) :
    scalar G (synth (trials C) x)≤4*t*mass (deg G) (synth (trials C) x) := by
  calc
    _ ≤ ∑ i,∑ j,G i j*(2*∑ b,(x b)^2*|marker (C b) i-marker (C b) j|) :=
      sum_le_sum fun i _ => sum_le_sum fun j _ =>
        mul_le_mul_of_nonneg_left (trial_edge hp x i j) (hg.nn _ _)
    _ = ∑ b,2*(x b)^2*variation G (marker (C b)) := by
      simp only [variation,mul_sum]
      conv_rhs => rw [sum_comm]
      refine sum_congr rfl fun i _ => ?_
      conv_rhs => rw [sum_comm]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ _ := by
      rw [trial_mass hp,mul_sum]
      refine sum_le_sum fun b _ => ?_
      rw [variation_boundary hg]
      linarith only [mul_le_mul_of_nonneg_left (hp.low b).2 (sq_nonneg (x b))]

theorem gap_rejects (hg : Graph G) (hd : ∀ i,0<deg G i)
    (he : GapAt G r δ) (ht : 2*t<δ) : ¬Packs G t r := by
  rintro ⟨C,hc⟩
  obtain ⟨x,hx,hu⟩ := he (trials C) (trial_independent hc hd)
  linarith only [hu,trial_energy hg hc x,
    mul_lt_mul_of_pos_right ht (trial_independent hc hd x hx)]

#print axioms trial_edge
#print axioms trial_energy
#print axioms gap_rejects
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n k : ℕ} {G : Weights n} {δ φ : ℝ}

noncomputable def guaranteed (k : ℕ) (δ : ℝ) := δ/(5*(k:ℝ)*(k+1))

theorem guaranteed_range (hk : 1≤k) (hδ : 0<δ) (hu : δ≤2) :
    0<guaranteed k δ ∧ guaranteed k δ≤1 ∧ 2*limitCut (guaranteed k δ) (k+1)<δ := by
  have he : (1:ℝ)≤k := by exact_mod_cast hk
  have hp : 0<5*(k:ℝ)*(k+1) := by positivity
  refine ⟨div_pos hδ hp,(div_le_iff₀ hp).mpr (by nlinarith),?_⟩
  unfold limitCut guaranteed
  push_cast
  field_simp
  nlinarith

theorem slow_partition (hg : Graph G) (hd : ∀ i,0<deg G i)
    (hn : 0<n) (hk : 1≤k) (hδ : 0<δ) (hu : δ≤2) (hs : GapAt G (k+1) δ) :
    ∃ r,1≤r ∧ r≤k ∧ ∃ a : Fin n → Fin r,Clusters G a (guaranteed k δ) := by
  obtain ⟨h1,_,h3⟩ := guaranteed_range hk hδ hu
  exact partition_exists hg hd hn hk h1.le (gap_rejects hg hd hs h3)

theorem few_slow_modes (hg : Graph G) (hd : ∀ i,0<deg G i)
    (hn : 0<n) (hk : 1≤k) (hδ : 0<δ) (hu : δ≤2) (hs : GapAt G (k+1) δ) :
    ∃ r,1≤r ∧ r≤k ∧ ∃ a : Fin n → Fin r,Clusters G a (guaranteed k δ) ∧
      ∀ (H : Fin r → Weights n) (eps : ℝ),0≤eps → (∀ b,Graph (H b)) →
      (∀ b,approximates (pieceGraph G a b) (H b) (eps*(guaranteed k δ)^2/389)) →
      ∀ w : Wave n,|energy (quantum (∑ b,H b)) w-energy (quantum G) w| ≤
        eps*energy (quantum G) w := by
  obtain ⟨h1,h2,h3⟩ := guaranteed_range hk hδ hu
  exact partition_transfer hg hd hn hk h1 h2 (gap_rejects hg hd hs h3)

#print axioms guaranteed_range
#print axioms slow_partition
#print axioms few_slow_modes
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {M : Weights d}
noncomputable def form (M : Weights d) (x : Fin d → ℝ) := x ⬝ᵥ M *ᵥ x
noncomputable def outer (x : Fin d → ℝ) : Weights d := vecMulVec x x

theorem form_nn (h : M.PosSemidef) (x : Fin d → ℝ) : 0≤form M x := by
  simpa only [form,star_trivial] using h.dotProduct_mulVec_nonneg x

theorem form_pos (h : M.PosDef) {x : Fin d → ℝ} (hx : x≠0) : 0<form M x := by
  simpa only [form,star_trivial] using h.dotProduct_mulVec_pos hx

theorem form_good (he : M.IsHermitian) (h : ∀ x : Fin d → ℝ,x≠0 → 0<form M x) :
    M.PosDef := by
  refine PosDef.of_dotProduct_mulVec_pos he ?_
  intro x hx
  simpa only [form,star_trivial] using h x hx

theorem pd_inv (h : M.PosDef) : M*M⁻¹=1 :=
    mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')

theorem inv_pd (h : M.PosDef) : M⁻¹*M=1 :=
    nonsing_inv_mul _ (isUnit_iff_ne_zero.mpr h.det_pos.ne')

theorem pd_symm (h : M.PosDef) : Mᵀ=M :=
    (conjTranspose_eq_transpose_of_trivial M).symm.trans h.isHermitian.eq

theorem dot_swap (h : M.PosDef) (x y : Fin d → ℝ) :
    x ⬝ᵥ M *ᵥ y=(M *ᵥ x) ⬝ᵥ y := by
  rw [dotProduct_mulVec,←mulVec_transpose,pd_symm h]

theorem inv_vec (h : M.PosDef) (x : Fin d → ℝ) : M *ᵥ (M⁻¹ *ᵥ x)=x := by
  rw [mulVec_mulVec,pd_inv h,one_mulVec]

theorem inverse_test (h : M.PosDef) (x v : Fin d → ℝ) (a : ℝ) :
    0 ≤ form M x-2*a*(x ⬝ᵥ v)+a^2*form M⁻¹ v := by
  have hh := form_nn h.posSemidef (x-a • M⁻¹ *ᵥ v)
  have he : (M⁻¹ *ᵥ v) ⬝ᵥ M *ᵥ x=x ⬝ᵥ v := by
    rw [dot_swap h,inv_vec h,dotProduct_comm]
  simp only [form,mulVec_sub,mulVec_smul,inv_vec h,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,he] at hh
  rw [dotProduct_comm (M⁻¹ *ᵥ v) v] at hh
  unfold form
  linarith only [hh]

theorem inverse_cauchy (h : M.PosDef) (x v : Fin d → ℝ) :
    (x ⬝ᵥ v)^2 ≤ form M x*form M⁻¹ v := by
  by_cases hx : x=0
  · simp [hx,form]
  have hp := form_pos h hx
  have hs := form_nn h.posSemidef (form M x • M⁻¹ *ᵥ v-(x ⬝ᵥ v) • x)
  have he : (M⁻¹ *ᵥ v) ⬝ᵥ M *ᵥ x=x ⬝ᵥ v := by
    rw [dot_swap h,inv_vec h,dotProduct_comm]
  simp only [form,mulVec_sub,mulVec_smul,inv_vec h,sub_dotProduct,dotProduct_sub,
    smul_dotProduct,dotProduct_smul,smul_eq_mul,he] at hs
  rw [dotProduct_comm (M⁻¹ *ᵥ v) v] at hs
  apply le_of_mul_le_mul_left _ hp
  unfold form
  linarith only [hs]

#print axioms form_nn
#print axioms form_pos
#print axioms form_good
#print axioms pd_inv
#print axioms inv_pd
#print axioms pd_symm
#print axioms dot_swap
#print axioms inv_vec
#print axioms inverse_test
#print axioms inverse_cauchy
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {M : Weights d}

theorem inv_lower (h : M.PosDef) (x : Fin d → ℝ) :
    x ⬝ᵥ x ≤ form M x*trace M⁻¹ := by
  rw [dotProduct,Matrix.trace,mul_sum]
  apply sum_le_sum
  intro i _
  have he := inverse_cauchy h x (Pi.single i 1)
  simpa [form,pow_two] using he

theorem step_pd (h : M.PosDef) (ht : trace M⁻¹<1) : (M-1).PosDef := by
  refine form_good (h.isHermitian.sub isHermitian_one) ?_
  intro x hx
  have hm := (inv_lower h x).trans_lt (mul_lt_mul_of_pos_left ht (form_pos h hx))
  simp only [form,sub_mulVec,one_mulVec,dotProduct_sub] at hm ⊢
  linarith only [hm]

theorem outer_symmetric (v : Fin d → ℝ) : (outer v).IsHermitian := by
  rw [IsHermitian,conjTranspose_eq_transpose_of_trivial]
  ext i j
  exact mul_comm _ _

theorem outer_vec (v x : Fin d → ℝ) : (outer v) *ᵥ x=(x ⬝ᵥ v) • v := by
  ext i
  simp only [outer,mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,
    sum_mul]
  exact sum_congr rfl fun j _ => by ring

theorem outer_form (v x : Fin d → ℝ) : form (outer v) x=(x ⬝ᵥ v)^2 := by
  rw [form,outer_vec,dotProduct_smul,smul_eq_mul,pow_two]

theorem form_add_smul (A B : Weights d) (a : ℝ) (x : Fin d → ℝ) :
    form (A+a • B) x=form A x+a*form B x := by
  rw [form,form,form,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]

theorem rank_pd (h : M.PosDef) (v : Fin d → ℝ) {s : ℝ}
    (hs : 0<1+s*form M⁻¹ v) : (M+s • outer v).PosDef := by
  have hy : (s • outer v).IsHermitian := by
    rw [IsHermitian,conjTranspose_smul,star_trivial,(outer_symmetric v).eq]
  refine form_good (h.isHermitian.add hy) ?_
  intro x hx
  rw [form_add_smul,outer_form]
  have hz := form_pos h hx
  rcases le_total 0 s with he|he
  · exact add_pos_of_pos_of_nonneg hz (mul_nonneg he (sq_nonneg _))
  linarith only [mul_pos hs hz,mul_le_mul_of_nonpos_left (inverse_cauchy h x v) he]

theorem outer_mul (v w : Fin d → ℝ) :
    outer v * outer w=(v ⬝ᵥ w) • vecMulVec v w := by
  rw [outer,outer,Matrix.mul_vecMulVec]
  change vecMulVec ((outer v) *ᵥ w) w=_
  rw [outer_vec,dotProduct_comm]
  ext i j
  simp [vecMulVec,mul_assoc]

#print axioms inv_lower
#print axioms step_pd
#print axioms outer_symmetric
#print axioms outer_vec
#print axioms outer_form
#print axioms form_add_smul
#print axioms rank_pd
#print axioms outer_mul
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {M : Weights d}

theorem outer_right (h : M.PosDef) (v : Fin d → ℝ) :
    outer v*M⁻¹=vecMulVec v (M⁻¹ *ᵥ v) := by
  rw [outer,vecMulVec_mul,←mulVec_transpose,pd_symm h.inv]

theorem outer_left (h : M.PosDef) (v : Fin d → ℝ) :
    M*outer (M⁻¹ *ᵥ v)=vecMulVec v (M⁻¹ *ᵥ v) := by
  rw [outer,mul_vecMulVec,inv_vec h]

theorem inverse_update (h : M.PosDef) (v : Fin d → ℝ) {s : ℝ}
    (hs : 0<1+s*form M⁻¹ v) :
    (M+s • outer v)⁻¹=M⁻¹-(s/(1+s*form M⁻¹ v)) • outer (M⁻¹ *ᵥ v) := by
  apply Matrix.inv_eq_right_inv
  simp only [mul_sub,add_mul,mul_smul_comm,smul_mul_assoc,pd_inv h,outer_left h,
    outer_right h,outer_mul,smul_smul]
  ext i j
  simp only [Matrix.add_apply,Matrix.sub_apply,Matrix.smul_apply,smul_eq_mul]
  unfold form at hs ⊢
  field_simp
  ring

theorem update_trace (h : M.PosDef) (v : Fin d → ℝ) {s : ℝ}
    (hs : 0<1+s*form M⁻¹ v) :
    trace (M+s • outer v)⁻¹=trace M⁻¹-s/(1+s*form M⁻¹ v)*form (M⁻¹*M⁻¹) v := by
  rw [inverse_update h v hs,trace_sub,trace_smul,smul_eq_mul,outer,trace_vecMulVec,
    form,form,←mulVec_mulVec,dot_swap h.inv v (M⁻¹ *ᵥ v)]

theorem square_form (h : M.PosDef) (v : Fin d → ℝ) :
    form (M*M) v=(M *ᵥ v) ⬝ᵥ (M *ᵥ v) := by
  rw [form,←mulVec_mulVec,dot_swap h]

theorem square_form_pos (h : M.PosDef) {v : Fin d → ℝ} (hv : v≠0) :
    0<form (M*M) v := by
  have hz : M *ᵥ v≠0 := by
    intro he
    have hp := form_pos h hv
    rw [form,he,dotProduct_zero] at hp
    exact (lt_irrefl _) hp
  rw [square_form h]
  simpa only [form,one_mulVec] using form_pos (M := (1:Weights d)) PosDef.one hz

#print axioms outer_right
#print axioms outer_left
#print axioms inverse_update
#print axioms update_trace
#print axioms square_form
#print axioms square_form_pos
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {A B : Weights d} {s : ℝ}

theorem inverse_gap (ha : A.PosDef) (hb : B.PosDef) (he : B=A+s • (1:Weights d)) :
    A⁻¹-B⁻¹=s • (A⁻¹*B⁻¹) := by
  calc
    _ = A⁻¹*(B-A)*B⁻¹ := by
      rw [mul_sub,sub_mul,mul_assoc,pd_inv hb,inv_pd ha,mul_one,one_mul]
    _ = _ := by rw [show B-A=s • (1:Weights d) by rw [he,add_sub_cancel_left],
      mul_smul_comm,mul_one,smul_mul_assoc]

theorem inverse_gap_left (ha : A.PosDef) (hb : B.PosDef) (he : B=A+s • (1:Weights d)) :
    A⁻¹-B⁻¹=s • (B⁻¹*A⁻¹) := by
  have e := congrArg Matrix.transpose (inverse_gap ha hb he)
  simpa only [transpose_sub,transpose_smul,transpose_mul,pd_symm ha.inv,pd_symm hb.inv] using e

theorem test_trace (M : Weights d) :
    trace M=∑ i,form M (Pi.single i 1) := by
  simp [form,Matrix.trace]

theorem square_trace [NeZero d] (h : A.PosDef) : 0<trace (A*A) := by
  rw [test_trace]
  refine sum_pos (fun i _ => square_form_pos h ?_) univ_nonempty
  intro hh
  have he := congrFun hh i
  simp at he

theorem sandwich_trace (h : A.PosDef) (hb : B.IsHermitian) :
    0≤trace (B*A*B) := by
  have he := h.posSemidef.mul_mul_conjTranspose_same B
  rw [hb.eq] at he
  exact he.trace_nonneg

theorem upper_trace_bound (ha : A.PosDef) (hb : B.PosDef)
    (he : B=A+s • (1:Weights d)) :
    s*trace (B⁻¹*B⁻¹) ≤ trace A⁻¹-trace B⁻¹ := by
  have e : A⁻¹-B⁻¹=s • (B⁻¹*B⁻¹)+s^2 • (B⁻¹*A⁻¹*B⁻¹) := by
    have h1 := inverse_gap ha hb he
    have h2 := sub_eq_iff_eq_add.mp (inverse_gap_left ha hb he)
    rw [h1]
    conv_lhs => rw [h2]
    rw [add_mul,smul_mul_assoc,smul_add,smul_smul,pow_two,add_comm]
  rw [←trace_sub,e,trace_add,trace_smul,trace_smul,smul_eq_mul,smul_eq_mul]
  exact le_add_of_nonneg_right
    (mul_nonneg (sq_nonneg _) (sandwich_trace ha.inv hb.inv.isHermitian))

#print axioms inverse_gap
#print axioms inverse_gap_left
#print axioms test_trace
#print axioms square_trace
#print axioms sandwich_trace
#print axioms upper_trace_bound
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {A B N Z : Weights d} {s : ℝ}

theorem gap_strict [NeZero d] (ha : A.PosDef) (hb : B.PosDef) (hs : 0<s)
    (he : B=A+s • (1:Weights d)) :
    0<trace A⁻¹-trace B⁻¹ :=
    (mul_pos hs (square_trace hb.inv)).trans_le (upper_trace_bound ha hb he)

theorem trace_quadratic (hn : N.PosDef) (hz : Z.PosDef) (x : ℝ) :
    0≤trace (N*Z*N)-2*x*trace (N*Z)+x^2*trace Z := by
  have hi : (x • (1:Weights d)).IsHermitian := by
    simp [IsHermitian]
  have ht := sandwich_trace hz (hn.isHermitian.sub hi)
  simp only [sub_mul,mul_sub,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,
    trace_sub,trace_smul,smul_eq_mul] at ht
  rw [trace_mul_comm Z N] at ht
  linarith only [ht]

theorem lower_algebra (hn : N.PosDef) (hz : Z.PosDef) (he : N-Z=N*Z)
    (ht : trace Z≤1) :
    trace N-trace Z+(trace N-trace Z)^2 ≤ trace (N*N) := by
  let u := trace N-trace Z
  have h1 : trace (N*Z)=u := by rw [←he,trace_sub]
  have h2 : trace (N*Z*N)=trace (N*N)-u := by
    rw [←he,sub_mul,trace_sub,trace_mul_comm Z N,h1]
  have ht' := trace_quadratic hn hz u
  rw [h2,h1] at ht'
  change u+u^2≤_
  linarith only [ht',mul_le_mul_of_nonneg_left ht (sq_nonneg u)]

theorem lower_trace_bound (ha : A.PosDef) (hb : B.PosDef) (he : B=A+1)
    (ht : trace B⁻¹≤1) :
    trace A⁻¹-trace B⁻¹+(trace A⁻¹-trace B⁻¹)^2 ≤ trace (A⁻¹*A⁻¹) := by
  apply lower_algebra ha.inv hb.inv _ ht
  simpa only [one_smul] using inverse_gap (s := (1:ℝ)) ha hb (by simpa using he)

#print axioms gap_strict
#print axioms trace_quadratic
#print axioms lower_algebra
#print axioms lower_trace_bound
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {V : ι → Fin d → ℝ}

def Frame (V : ι → Fin d → ℝ) : Prop :=
  ∀ M : Weights d,(∑ i,form M (V i))=trace M

theorem frame_rows (V : ι → Fin d → ℝ)
    (h : ∀ i j,∑ e,V e i*V e j=if i=j then 1 else 0) : Frame V := by
  intro M
  have he (x : Fin d → ℝ) : form M x=∑ i,∑ j,M i j*(x i*x j) := by
    simp only [form,dotProduct,mulVec,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  simp only [he]
  rw [sum_comm,Matrix.trace]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  simp [←mul_sum,h,mul_ite]

theorem Frame.active [NeZero d] (hv : Frame V) : ∃ e,V e≠0 := by
  by_contra! hall
  have hh := hv (1:Weights d)
  have ht : 0<trace (1:Weights d) := PosDef.trace_pos PosDef.one
  simp only [hall,form,zero_dotProduct,sum_const_zero] at hh
  exact ht.ne hh

theorem Frame.select [NeZero d] (hv : Frame V) (a b : ι → ℝ)
    (hz : ∀ e,V e=0 → a e=b e) (hs : ∑ e,a e≤∑ e,b e) : ∃ e,V e≠0 ∧ a e≤b e := by
  by_contra h
  have ht (e) (he : V e≠0) : b e<a e := lt_of_not_ge (fun hh => h ⟨e,he,hh⟩)
  have hl (e) : b e≤a e := by
    by_cases he : V e=0
    · exact (hz e he).ge
    exact (ht e he).le
  obtain ⟨e,he⟩ := hv.active
  exact (not_lt_of_ge hs) (sum_lt_sum (fun j _ => hl j) ⟨e,mem_univ e,ht e he⟩)

noncomputable def upperPrice (P : Weights d) (u : ℝ) (v : Fin d → ℝ) :=
    form (P*P) v/u+form P v
noncomputable def lowerPrice (N : Weights d) (a : ℝ) (v : Fin d → ℝ) :=
    form (N*N) v/a-form N v

theorem Frame.upper (hv : Frame V) (P : Weights d) (u : ℝ) :
    (∑ e,upperPrice P u (V e))=trace (P*P)/u+trace P := by
  simp only [upperPrice,sum_add_distrib,←sum_div,hv _]

theorem Frame.lower (hv : Frame V) (N : Weights d) (a : ℝ) :
    (∑ e,lowerPrice N a (V e))=trace (N*N)/a-trace N := by
  simp only [lowerPrice,sum_sub_distrib,←sum_div,hv _]

#print axioms frame_rows
#print axioms Frame.active
#print axioms Frame.select
#print axioms Frame.upper
#print axioms Frame.lower
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {V : ι → Fin d → ℝ}
    {A B : Weights d} {s t β : ℝ}

theorem upper_estimate [NeZero d] (ha : A.PosDef) (hb : B.PosDef) (hs : 0<s)
    (he : B=A+s • (1:Weights d)) (hu : trace A⁻¹≤β) :
    trace (B⁻¹*B⁻¹)/(trace A⁻¹-trace B⁻¹)+trace B⁻¹≤1/s+β := by
  have hg := gap_strict ha hb hs he
  apply add_le_add _ (by linarith only [hu,hg])
  rw [div_le_div_iff₀ hg hs]
  linarith only [upper_trace_bound ha hb he]

theorem lower_gap [NeZero d] (ha : A.PosDef) (hb : B.PosDef) (he : B=A+1) :
    0<trace A⁻¹-trace B⁻¹ :=
    gap_strict ha hb (by norm_num : (0:ℝ)<1) (by simpa using he)

theorem lower_estimate [NeZero d] (ha : A.PosDef) (hb : B.PosDef) (he : B=A+1)
    (hl : trace B⁻¹≤t) (ht : t≤1) :
    1-t≤trace (A⁻¹*A⁻¹)/(trace A⁻¹-trace B⁻¹)-trace A⁻¹ := by
  have hg := lower_gap ha hb he
  rw [le_sub_iff_add_le,le_div_iff₀ hg]
  linarith only [lower_trace_bound ha hb he (hl.trans ht),mul_le_mul_of_nonneg_right hl hg.le]

theorem choose_edge [NeZero d] (hv : Frame V) {U L : Weights d}
    (hu : U.PosDef) (hl : L.PosDef) (ha : A.PosDef) (hb : B.PosDef)
    (h1 : A=U+s • (1:Weights d)) (h2 : L=B+1)
    (hu' : trace U⁻¹≤β) (hl' : trace L⁻¹≤t) (hs : 0<s) (ht : t≤1)
    (he : 1/s+β≤1-t) :
    ∃ e,V e≠0 ∧ upperPrice A⁻¹ (trace U⁻¹-trace A⁻¹) (V e)≤
      lowerPrice B⁻¹ (trace B⁻¹-trace L⁻¹) (V e) := by
  apply hv.select
  · intro e hz
    simp [hz,upperPrice,lowerPrice,form]
  rw [hv.upper,hv.lower]
  exact (upper_estimate hu ha hs h1 hu').trans
    (he.trans (lower_estimate hb hl h2 hl' ht))

theorem strict_price {v : Fin d → ℝ} (ha : A.PosDef) (hv : v≠0) {u : ℝ} (hu : 0<u) :
    form A v<upperPrice A u v :=
  lt_add_of_pos_left _ (div_pos (square_form_pos ha hv) hu)

#print axioms upper_estimate
#print axioms lower_gap
#print axioms lower_estimate
#print axioms choose_edge
#print axioms strict_price
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {A : Weights d} {v : Fin d → ℝ} {c u z : ℝ}

theorem pay_upper (ha : A.PosDef) (hv : v≠0) (hu : 0<u)
    (hp : upperPrice A⁻¹ u v≤c) :
    (A-(1/c) • outer v).PosDef ∧ trace (A-(1/c) • outer v)⁻¹≤trace A⁻¹+u := by
  have hx := (strict_price ha.inv hv hu).trans_le hp
  have hc := (form_pos ha.inv hv).trans hx
  have hs : 0<1+(-(1/c))*form A⁻¹ v := by
    field_simp
    linarith only [hx]
  rw [sub_eq_add_neg,←neg_smul]
  refine ⟨rank_pd ha v hs,?_⟩
  rw [update_trace ha v hs]
  have he : -(1/c)/(1+-(1/c)*form A⁻¹ v)=-(1/(c-form A⁻¹ v)) := by
    have hd := sub_pos.mpr hx
    rw [div_eq_iff hs.ne']
    field_simp
    ring
  rw [he]
  have h := (div_le_iff₀ hu).mp (le_sub_iff_add_le.mpr (show
    form (A⁻¹*A⁻¹) v/u+form A⁻¹ v ≤ c from hp))
  have h1 : form (A⁻¹*A⁻¹) v/(c-form A⁻¹ v)≤u := by
    rw [div_le_iff₀ (sub_pos.mpr hx)]
    linarith only [h]
  rw [neg_mul,one_div,inv_mul_eq_div]
  linarith only [h1]

theorem pay_lower (ha : A.PosDef) (hc : 0<c) (hz : 0<z)
    (hp : c≤lowerPrice A⁻¹ z v) :
    (A+(1/c) • outer v).PosDef ∧ trace (A+(1/c) • outer v)⁻¹≤trace A⁻¹-z := by
  have hx := form_nn ha.inv.posSemidef v
  have hs : 0<1+1/c*form A⁻¹ v := by positivity
  refine ⟨rank_pd ha v hs,?_⟩
  rw [update_trace ha v hs]
  have he : 1/c/(1+1/c*form A⁻¹ v)=1/(c+form A⁻¹ v) := by
    field_simp
  rw [he,one_div,inv_mul_eq_div]
  apply sub_le_sub_left
  rw [le_div_iff₀ (show 0<c+form A⁻¹ v by positivity),mul_comm]
  exact (le_div_iff₀ hz).mp (le_sub_iff_add_le.mp hp)

#print axioms pay_upper
#print axioms pay_lower
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {V : ι → Fin d → ℝ}
    {A : Weights d} {l u t β s : ℝ}

structure Between (A : Weights d) (l u t β : ℝ) : Prop where
  lower : (A-l • (1:Weights d)).PosDef
  upper : (u • (1:Weights d)-A).PosDef
  lo : trace (A-l • (1:Weights d))⁻¹≤t
  hi : trace (u • (1:Weights d)-A)⁻¹≤β

theorem barrier_next [NeZero d] (hv : Frame V) (h : Between A l u t β)
    (ht : t<1) (hs : 0<s) (he : 1/s+β≤1-t) :
    ∃ e : ι,∃ w : ℝ,0<w ∧ Between (A+w • outer (V e)) (l+1) (u+s) t β := by
  let L := A-l • (1:Weights d)
  let U := u • (1:Weights d)-A
  let X := U+s • (1:Weights d)
  let Y := L-1
  have hx : X.PosDef := h.upper.add (PosDef.one.smul hs)
  have hy : Y.PosDef := step_pd h.lower (h.lo.trans_lt ht)
  have h1 : X=U+s • (1:Weights d) := rfl
  have h2 : L=Y+1 := (sub_add_cancel _ _).symm
  obtain ⟨e,hv',hc⟩ := choose_edge hv h.upper h.lower hx hy h1 h2 h.hi h.lo hs ht.le he
  let c := upperPrice X⁻¹ (trace U⁻¹-trace X⁻¹) (V e)
  have hu := gap_strict h.upper hx hs h1
  have hz := lower_gap hy h.lower h2
  have hp : 0<c := (form_pos hx.inv hv').trans (strict_price hx.inv hv' hu)
  have up := pay_upper hx hv' hu (le_refl c)
  have low := pay_lower hy hp hz hc
  have leq : A+(1/c) • outer (V e)-(l+1) • (1:Weights d)=Y+(1/c) • outer (V e) := by
    unfold Y L
    rw [add_smul,one_smul]
    abel
  have ueq : (u+s) • (1:Weights d)-(A+(1/c) • outer (V e))=X-(1/c) • outer (V e) := by
    unfold X U
    rw [add_smul]
    abel
  refine ⟨e,1/c,by positivity,?_,?_,?_,?_⟩
  · rw [leq]; exact low.1
  · rw [ueq]; exact up.1
  · rw [leq]
    exact low.2.trans (by rw [sub_sub_cancel]; exact h.lo)
  · rw [ueq]
    exact up.2.trans (by rw [add_sub_cancel]; exact h.hi)

#print axioms barrier_next
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {V : ι → Fin d → ℝ}
    {A : Weights d} {l u t β s : ℝ}

noncomputable def combine (V : ι → Fin d → ℝ) (p : ι → ℝ) : Weights d :=
    ∑ e,p e • outer (V e)

noncomputable def used (p : ι → ℝ) := univ.filter fun e => p e≠0

noncomputable def extra [DecidableEq ι] (p : ι → ℝ) (e : ι) (w : ℝ) (i : ι) :=
    p i+if i=e then w else 0

theorem extra_sum [DecidableEq ι] (V : ι → Fin d → ℝ) (p : ι → ℝ) (e : ι) (w : ℝ) :
    combine V (extra p e w)=combine V p+w • outer (V e) := by
  simp [combine,extra,add_smul,sum_add_distrib,ite_smul]

theorem extra_count [DecidableEq ι] (p : ι → ℝ) (e : ι) (w : ℝ) :
    (used (extra p e w)).card≤(used p).card+1 := by
  apply le_trans _ (card_insert_le e (used p))
  apply card_le_card
  intro i hi
  by_cases h : i=e
  · exact mem_insert.mpr (.inl h)
  have ht := (mem_filter.mp hi).2
  exact mem_insert.mpr (.inr (mem_filter.mpr ⟨mem_univ _,by simpa [extra,h] using ht⟩))

omit [Fintype ι] in
theorem extra_nn [DecidableEq ι] {p : ι → ℝ} (hp : ∀ i,0≤p i) (e : ι) {w : ℝ} (hw : 0<w) :
    ∀ i,0≤extra p e w i := by
  intro i
  refine add_nonneg (hp i) ?_
  split
  · exact hw.le
  · exact le_rfl

theorem run_steps [NeZero d] (hv : Frame V) (h : Between 0 l u t β (d := d))
    (ht : t<1) (hs : 0<s) (he : 1/s+β≤1-t) (m : ℕ) :
    ∃ p : ι → ℝ,(∀ i,0≤p i) ∧ (used p).card≤m ∧
      Between (combine V p) (l+m) (u+m*s) t β := by
  classical
  induction m with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,by simp [used],?_⟩
    simpa [combine] using h
  | succ m ih =>
    obtain ⟨p,hp,hk,hb⟩ := ih
    obtain ⟨e,w,hw,hc⟩ := barrier_next hv hb ht hs he
    refine ⟨extra p e w,extra_nn hp e hw,(extra_count p e w).trans (Nat.succ_le_succ hk),?_⟩
    rw [extra_sum,Nat.cast_succ,add_mul,one_mul,←add_assoc,←add_assoc]
    exact hc

#print axioms extra_sum
#print axioms extra_count
#print axioms extra_nn
#print axioms run_steps
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {V : ι → Fin d → ℝ}
    {t β : ℝ}

theorem scalar_inv {a : ℝ} (ha : 0<a) :
    (a • (1:Weights d))⁻¹=(1/a) • (1:Weights d) := by
  apply Matrix.inv_eq_right_inv
  rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,mul_one_div,div_self ha.ne',one_smul]

theorem scalar_trace [NeZero d] (ht : 0<t) :
    trace ((d/t) • (1:Weights d))⁻¹=t := by
  have hd : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  rw [scalar_inv (by positivity : (0:ℝ)<d/t),trace_smul,trace_one,smul_eq_mul,Fintype.card_fin]
  field_simp

theorem barrier_start (d : ℕ) [NeZero d] (ht : 0<t) (hb : 0<β) :
    Between (0:Weights d) (-(d/t)) (d/β) t β := by
  have hd : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  constructor
  · rw [zero_sub,neg_smul,neg_neg]
    exact PosDef.one.smul (div_pos hd ht)
  · rw [sub_zero]
    exact PosDef.one.smul (div_pos hd hb)
  · rw [zero_sub,neg_smul,neg_neg,scalar_trace ht]
  · rw [sub_zero,scalar_trace hb]

noncomputable def stepSize (t : ℝ) := (1+t)/(1-t)
noncomputable def allowance (t : ℝ) := t*(1-t)/(1+t)
noncomputable def rescale (t m : ℝ) := (1-t)/(m*(1+t^2))

theorem barrier_run [NeZero d] (hv : Frame V) (ht : 0<t) (ht' : t<1) (m : ℕ) :
    ∃ p : ι → ℝ,(∀ i,0≤p i) ∧ (used p).card≤m ∧
      Between (combine V p) (-(d/t)+m) (d/allowance t+m*stepSize t) t (allowance t) := by
  have hd := sub_pos.mpr ht'
  have hb : 0<allowance t := by unfold allowance; positivity
  have hs : 0<stepSize t := by unfold stepSize; positivity
  have he : 1/stepSize t+allowance t=1-t := by
    unfold stepSize allowance
    field_simp
  exact run_steps hv (barrier_start d ht hb) ht' hs he.le m

#print axioms scalar_inv
#print axioms scalar_trace
#print axioms barrier_start
#print axioms barrier_run
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {M : Weights d} {t m r : ℝ}

theorem rescale_pos (ht : t<1) (hm : 0<m) : 0<rescale t m := by
  have := sub_pos.mpr ht
  unfold rescale
  positivity

theorem rescale_lower (ht : 0<t) (ht' : t<1) (hm : 0<m) (he : r≤m*t^2) :
    1-2*t/(1+t^2) ≤ rescale t m * (-(r/t)+m) := by
  calc
    _ = rescale t m * (-(m*t^2/t)+m) := by
      unfold rescale
      field_simp
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (neg_le_neg (div_le_div_of_nonneg_right he ht.le)) le_rfl)
      (rescale_pos ht' hm).le

theorem rescale_upper (ht : 0<t) (ht' : t<1) (hm : 0<m) (he : r≤m*t^2) :
    rescale t m*(r/allowance t+m*stepSize t) ≤ 1+2*t/(1+t^2) := by
  have ht0 := sub_pos.mpr ht'
  have hb : 0<allowance t := by unfold allowance; positivity
  calc
    _ ≤ rescale t m*(m*t^2/allowance t+m*stepSize t) := mul_le_mul_of_nonneg_left
      (add_le_add (div_le_div_of_nonneg_right he hb.le) le_rfl) (rescale_pos ht' hm).le
    _ = _ := by
      unfold rescale allowance stepSize
      field_simp
      ring

theorem interval_form {l u β : ℝ} (h : Between M l u t β) (x : Fin d → ℝ) :
    l*(x ⬝ᵥ x)≤form M x ∧ form M x≤u*(x ⬝ᵥ x) := by
  have h1 := form_nn h.lower.posSemidef x
  have h2 := form_nn h.upper.posSemidef x
  simp only [form,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul]
    at h1 h2 ⊢
  exact ⟨sub_nonneg.mp h1,sub_nonneg.mp h2⟩

theorem relative_form (ht : 0<t) (ht' : t<1) (hm : 0<m) (he : r≤m*t^2)
    (h : Between M (-(r/t)+m) (r/allowance t+m*stepSize t) t (allowance t))
    (x : Fin d → ℝ) :
    |rescale t m*form M x-x ⬝ᵥ x|≤(2*t)*(x ⬝ᵥ x) := by
  have hx : 0≤x ⬝ᵥ x := by
    simpa only [form,one_mulVec] using
      form_nn (PosDef.one (n := Fin d) (R := ℝ)).posSemidef x
  have hp := rescale_pos ht' hm
  have hu := (interval_form h x).2
  have hl := (interval_form h x).1
  have hb : 2*t/(1+t^2)≤2*t := div_le_self (by positivity) (by nlinarith [sq_nonneg t])
  have h1 := mul_le_mul_of_nonneg_right (rescale_lower ht ht' hm he) hx
  have h2 := mul_le_mul_of_nonneg_right (rescale_upper ht ht' hm he) hx
  apply le_trans _ (mul_le_mul_of_nonneg_right hb hx)
  rw [abs_le]
  constructor
  · linarith only [h1,mul_le_mul_of_nonneg_left hl hp.le]
  · linarith only [h2,mul_le_mul_of_nonneg_left hu hp.le]

#print axioms rescale_pos
#print axioms rescale_lower
#print axioms rescale_upper
#print axioms interval_form
#print axioms relative_form
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {V : ι → Fin d → ℝ}

theorem combine_value (V : ι → Fin d → ℝ) (p : ι → ℝ) (x : Fin d → ℝ) :
    form (combine V p) x=∑ e,p e*(x ⬝ᵥ V e)^2 := by
  simp only [combine,←outer_form,form,Matrix.sum_mulVec,smul_mulVec,dotProduct_sum,
    dotProduct_smul,smul_eq_mul]

theorem scale_used (p : ι → ℝ) (w : ℝ) :
    used (fun e => w*p e) ⊆ used p := by
  intro e he
  refine mem_filter.mpr ⟨mem_univ _,fun hz => (mem_filter.mp he).2 ?_⟩
  simp [hz]

theorem Frame.weighted (hv : Frame V) {m : ℕ} {η : ℝ} (hη : 0<η) (hu : η≤1)
    (hm : 4*(d:ℝ)≤m*η^2) :
    ∃ p : ι → ℝ,(∀ i,0≤p i) ∧ (used p).card≤m ∧
      ∀ x : Fin d → ℝ,|(∑ e,p e*(x ⬝ᵥ V e)^2)-x ⬝ᵥ x|≤η*(x ⬝ᵥ x) := by
  by_cases hz : d=0
  · subst d
    exact ⟨fun _ => 0,fun _ => le_rfl,by simp [used],by simp [dotProduct]⟩
  let _ : NeZero d := ⟨hz⟩
  have hd : (0:ℝ)<d := by exact_mod_cast Nat.pos_of_ne_zero hz
  have hm' : (0:ℝ)<m := pos_of_mul_pos_left ((by positivity : (0:ℝ)<4*d).trans_le hm)
    (sq_nonneg η)
  let t := η/2
  have ht : 0<t := half_pos hη
  have ht' : t<1 := by unfold t; linarith only [hu]
  have he : (d:ℝ)≤m*t^2 := by unfold t; linarith only [hm]
  obtain ⟨p,hp,hk,hb⟩ := barrier_run hv ht ht' m
  let w := rescale t m
  refine ⟨fun i => w*p i,fun i => mul_nonneg (rescale_pos ht' hm').le (hp i),
    (card_le_card (scale_used p w)).trans hk,?_⟩
  intro x
  have hh := relative_form ht ht' hm' he hb x
  rw [combine_value,show 2*t=η by unfold t; ring,mul_sum] at hh
  simpa only [w,mul_assoc] using hh

#print axioms combine_value
#print axioms scale_used
#print axioms Frame.weighted
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {d : ℕ} {ι : Type} [Fintype ι] {S : Submodule ℝ (EuclideanSpace ℝ ι)}

noncomputable def rows (b : OrthonormalBasis (Fin d) ℝ S) (e : ι) (i : Fin d) :=
    (b i).val e

theorem rows_frame (b : OrthonormalBasis (Fin d) ℝ S) : Frame (rows b) := by
  apply frame_rows
  intro i j
  have he := b.inner_eq_ite j i
  rw [S.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,star_trivial] at he
  simpa only [rows,dotProduct,eq_comm (a := j)] using he

theorem rows_apply (b : OrthonormalBasis (Fin d) ℝ S) (x : S) (e : ι) :
    (b.repr x).ofLp ⬝ᵥ rows b e = x.val e := by
  let p : S →ₗ[ℝ] ℝ := (EuclideanSpace.proj e).toLinearMap.comp S.subtype
  have he := congrArg p (b.sum_repr x)
  rw [map_sum] at he
  simp only [map_smul,smul_eq_mul] at he
  exact he

theorem rows_norm (b : OrthonormalBasis (Fin d) ℝ S) (x : S) :
    (b.repr x).ofLp ⬝ᵥ (b.repr x).ofLp=∑ e,(x.val e)^2 := by
  have he := b.repr.inner_map_map x x
  rw [S.coe_inner,EuclideanSpace.inner_eq_star_dotProduct,
    EuclideanSpace.inner_eq_star_dotProduct,star_trivial,star_trivial] at he
  simpa only [dotProduct,pow_two] using he

theorem sparse_subspace (S : Submodule ℝ (EuclideanSpace ℝ ι)) {m : ℕ} {η : ℝ}
    (hη : 0<η) (hu : η≤1) (hm : 4*(Module.finrank ℝ S:ℝ)≤m*η^2) :
    ∃ p : ι → ℝ,(∀ i,0≤p i) ∧ (used p).card≤m ∧
      ∀ x : EuclideanSpace ℝ ι,x ∈ S →
        |(∑ e,p e*(x e)^2)-(∑ e,(x e)^2)|≤η*(∑ e,(x e)^2) := by
  let b := stdOrthonormalBasis ℝ S
  obtain ⟨p,hp,hk,hh⟩ := (rows_frame b).weighted hη hu hm
  refine ⟨p,hp,hk,fun x hx => ?_⟩
  have hb := hh (b.repr ⟨x,hx⟩).ofLp
  simpa only [rows_apply,rows_norm] using hb

#print axioms rows_frame
#print axioms rows_apply
#print axioms rows_norm
#print axioms sparse_subspace
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n}

abbrev Ordered (n : ℕ) := Fin n × Fin n

noncomputable def live (G : Weights n) : Finset (Fin n) := by
  classical
  exact univ.filter fun i => ∃ j,G i j≠0

theorem vertex_live {i j : Fin n} (h : G i j≠0) : i∈live G := by
  classical
  exact mem_filter.mpr ⟨mem_univ _,j,h⟩

noncomputable def pad (A : Finset (Fin n)) (x : A → ℝ) (i : Fin n) :=
    if h : i∈A then x ⟨i,h⟩ else 0

noncomputable def differences (G : Weights n) (x : Fin n → ℝ) :
    EuclideanSpace ℝ (Ordered n) :=
    WithLp.toLp 2 fun p => Real.sqrt (G p.1 p.2)*(x p.1-x p.2)

theorem difference_at (G : Weights n) (x : Fin n → ℝ) (p : Ordered n) :
    differences G x p=Real.sqrt (G p.1 p.2)*(x p.1-x p.2) := rfl

noncomputable def edgeMap (G : Weights n) : (live G → ℝ) →ₗ[ℝ] EuclideanSpace ℝ (Ordered n) where
  toFun x := differences G (pad (live G) x)
  map_add' x y := by
    ext p
    simp only [difference_at,PiLp.add_apply,pad,Pi.add_apply]
    split_ifs <;> ring
  map_smul' s x := by
    ext p
    simp only [difference_at,PiLp.smul_apply,pad,Pi.smul_apply,smul_eq_mul,RingHom.id_apply]
    split_ifs <;> ring

theorem differences_range (hg : Graph G) (x : Fin n → ℝ) :
    differences G x∈(edgeMap G).range := by
  refine ⟨fun i => x i.val,?_⟩
  change differences G (pad _ _) = _
  ext p
  by_cases he : G p.1 p.2=0
  · simp [difference_at,he]
  have hr : G p.2 p.1≠0 := by rw [symm_at hg.symm]; exact he
  simp [difference_at,pad,vertex_live he,vertex_live hr]

theorem edge_rank (G : Weights n) : Module.finrank ℝ (edgeMap G).range≤(live G).card := by
  simpa only [Module.finrank_pi,Fintype.card_coe] using (edgeMap G).finrank_range_le

theorem difference_sum (hg : Graph G) (x : Fin n → ℝ) :
    (∑ p,(differences G x p)^2)=scalar G x := by
  simp only [Fintype.sum_prod_type,difference_at,mul_pow,Real.sq_sqrt (hg.nn _ _),scalar]

#print axioms vertex_live
#print axioms difference_at
#print axioms differences_range
#print axioms edge_rank
#print axioms difference_sum
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G H : Weights n}

noncomputable def reweight (G : Weights n) (p : Ordered n → ℝ) : Weights n :=
    Matrix.of fun i j => ((p (i,j)+p (j,i))/2)*G i j

noncomputable def edgesOf (G : Weights n) :=
    univ.filter fun z : Ordered n => z.1<z.2 ∧ G z.1 z.2≠0

def Supported (G H : Weights n) : Prop := ∀ i j,G i j=0 → H i j=0

theorem reweighted (hg : Graph G) {p : Ordered n → ℝ} (hp : ∀ e,0≤p e) :
    Graph (reweight G p) := by
  constructor
  · ext i j
    simp [reweight,add_comm (p (j,i)),symm_at hg.symm j i]
  · intro i j
    exact mul_nonneg (div_nonneg (add_nonneg (hp _) (hp _)) (by norm_num : (0:ℝ)≤2)) (hg.nn i j)
  · intro i
    simp [reweight,hg.loop]

theorem reweight_supported (G : Weights n) (p : Ordered n → ℝ) : Supported G (reweight G p) := by
  intro i j he
  simp [reweight,he]

def forgetOrder (z : Ordered n) := (min z.1 z.2,max z.1 z.2)

theorem reweight_count (G : Weights n) (p : Ordered n → ℝ) :
    (edgesOf (reweight G p)).card≤(used p).card := by
  apply le_trans _ (card_image_le (s := used p) (f := forgetOrder))
  apply card_le_card
  rintro ⟨i,j⟩ hij
  obtain ⟨he,hn⟩ := (mem_filter.mp hij).2
  change i<j at he
  by_cases h0 : p (i,j)=0
  · have hh : p (j,i)≠0 := by
      intro hx
      exact hn (by simp [reweight,hx,h0])
    exact mem_image.mpr ⟨(j,i),mem_filter.mpr ⟨mem_univ _,hh⟩,
      by simp [forgetOrder,min_eq_right he.le,max_eq_left he.le]⟩
  exact mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h0⟩,
    by simp [forgetOrder,min_eq_left he.le,max_eq_right he.le]⟩

theorem weighted_differences (hg : Graph G) (p : Ordered n → ℝ) (x : Fin n → ℝ) :
    (∑ e,p e*(differences G x e)^2)=scalar (reweight G p) x := by
  let R i j := p (i,j)*(G i j*(x i-x j)^2)
  have he (i j : Fin n) :
      reweight G p i j*(x i-x j)^2=(R i j+R j i)/2 := by
    simp only [reweight,of_apply,R,symm_at hg.symm j i]
    ring
  simp only [Fintype.sum_prod_type,difference_at,mul_pow,Real.sq_sqrt (hg.nn _ _),scalar,
    he,←sum_div,sum_add_distrib]
  rw [sum_comm (f := fun i j => R j i)]
  unfold R
  ring

#print axioms reweighted
#print axioms reweight_supported
#print axioms reweight_count
#print axioms weighted_differences
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {η : ℝ}

theorem sparsify_scalar (hg : Graph G) (hη : 0<η) (hu : η≤1) :
    ∃ H,Graph H ∧ Supported G H ∧ approximates G H η ∧
      (edgesOf H).card≤⌈4*((live G).card:ℝ)/η^2⌉₊ := by
  let m := ⌈4*((live G).card:ℝ)/η^2⌉₊
  have he : 4*(Module.finrank ℝ (edgeMap G).range:ℝ)≤m*η^2 := by
    apply le_trans (b := 4*((live G).card:ℝ))
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast edge_rank G) (by norm_num)
    · exact (div_le_iff₀ (by positivity : 0<η^2)).mp (Nat.le_ceil _)
  obtain ⟨p,hp,hk,ha⟩ := sparse_subspace _ hη hu he
  refine ⟨reweight G p,reweighted hg hp,reweight_supported _ _,?_,
    (reweight_count G p).trans hk⟩
  intro x
  have hh := ha _ (differences_range hg x)
  rwa [weighted_differences hg,difference_sum hg] at hh

theorem sparse_size (hg : Graph G) (hη : 0<η) (hu : η≤1) :
    ∃ H,Graph H ∧ Supported G H ∧ approximates G H η ∧
      ((edgesOf H).card:ℝ)*η^2≤5*(live G).card := by
  obtain ⟨H,hh,hs,ha,hk⟩ := sparsify_scalar hg hη hu
  refine ⟨H,hh,hs,ha,?_⟩
  by_cases hz : (live G).card=0
  · simp [hz] at hk
    simp [hk,hz]
  have h1 : (1:ℝ)≤(live G).card := by exact_mod_cast Nat.pos_of_ne_zero hz
  have he : ((edgesOf H).card:ℝ)<4*((live G).card:ℝ)/η^2+1 :=
    lt_of_le_of_lt (Nat.cast_le.mpr hk) (Nat.ceil_lt_add_one (by positivity))
  have hf := (lt_div_iff₀ (by positivity : 0<η^2)).mp (sub_lt_iff_lt_add.mpr he)
  linarith only [hf,h1,show η^2≤1 by nlinarith]

#print axioms sparsify_scalar
#print axioms sparse_size
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {ι : Type} [Fintype ι]
    {G H : ι → Weights n} {η : ℝ}

theorem sum_graph (hg : ∀ i,Graph (G i)) : Graph (∑ i,G i) := by
  constructor
  · ext i j
    simp only [transpose_apply,Matrix.sum_apply]
    exact sum_congr rfl fun b _ => symm_at (hg b).symm _ _
  · intro i j
    rw [Matrix.sum_apply]
    exact sum_nonneg fun b _ => (hg b).nn i j
  · intro i
    rw [Matrix.sum_apply]
    exact sum_eq_zero fun b _ => (hg b).loop i

theorem sum_supported (hg : ∀ i,Graph (G i)) (hs : ∀ i,Supported (G i) (H i)) :
    Supported (∑ i,G i) (∑ i,H i) := by
  intro i j h
  rw [Matrix.sum_apply] at h ⊢
  have hh := (sum_eq_zero_iff_of_nonneg (fun b _ => (hg b).nn i j)).mp h
  exact sum_eq_zero fun b hb => hs b i j (hh b hb)

theorem sum_edge_count (H : ι → Weights n) :
    (edgesOf (∑ i,H i)).card≤∑ i,(edgesOf (H i)).card := by
  apply le_trans _ (card_biUnion_le (s := univ) (t := fun i => edgesOf (H i)))
  apply card_le_card
  intro e he
  obtain ⟨hlt,hn⟩ := (mem_filter.mp he).2
  by_contra hh
  apply hn
  rw [Matrix.sum_apply]
  apply sum_eq_zero
  intro i hi
  by_contra h
  exact hh (mem_biUnion.mpr ⟨i,hi,mem_filter.mpr ⟨mem_univ _,hlt,h⟩⟩)

theorem sum_budget (h : ∀ i,((edgesOf (H i)).card:ℝ)*η^2≤5*(live (G i)).card) :
    ((edgesOf (∑ i,H i)).card:ℝ)*η^2≤5*(∑ i,((live (G i)).card:ℝ)) := by
  have he := Nat.cast_le (α := ℝ) |>.mpr (sum_edge_count H)
  rw [Nat.cast_sum] at he
  refine (mul_le_mul_of_nonneg_right he (sq_nonneg η)).trans ?_
  rw [sum_mul,mul_sum]
  exact sum_le_sum fun i _ => h i

theorem simple_budget (G : ι → Weights n) :
    (∑ i,((live (G i)).card:ℝ))≤Fintype.card ι*(n:ℝ) := by
  calc
    _ ≤ ∑ _i : ι,(n:ℝ) := sum_le_sum fun i _ => Nat.cast_le.mpr
      (by simpa using card_le_univ (live (G i)))
    _ = _ := by simp

#print axioms sum_graph
#print axioms sum_supported
#print axioms sum_edge_count
#print axioms sum_budget
#print axioms simple_budget
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {ι : Type} [Fintype ι]
    {G H : ι → Weights n} {η φ eps : ℝ}

def QuantumApprox (G H : Weights n) (eps : ℝ) : Prop :=
    ∀ w : Wave n,|energy (quantum H) w-energy (quantum G) w|≤eps*energy (quantum G) w

structure Sparsifier (G H : Weights n) (η eps : ℝ) : Prop where
  graph : Graph H
  contained : Supported G H
  classicalError : approximates G H η
  quantumError : QuantumApprox G H eps

noncomputable def tolerance (φ eps : ℝ) := eps*φ^2/389

theorem scalar_sum (G : ι → Weights n) (x : Fin n → ℝ) :
    scalar (∑ i,G i) x=∑ i,scalar (G i) x := by
  simp only [scalar,Matrix.sum_apply,sum_mul]
  conv_rhs => rw [sum_comm]
  exact sum_congr rfl fun i _ => sum_comm

theorem sum_approx (h : ∀ i,approximates (G i) (H i) η) :
    approximates (∑ i,G i) (∑ i,H i) η := by
  intro x
  rw [scalar_sum,scalar_sum,←sum_sub_distrib,mul_sum]
  exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ => h i x)

theorem sparse_pieces (hg : ∀ i,Graph (G i)) (hc : ∀ i,Piece (G i) φ)
    (hφ : 0<φ) (hu : φ≤1) (he : 0<eps) (he' : eps≤1) :
    ∃ J,Sparsifier (∑ i,G i) J (tolerance φ eps) eps ∧
      ((edgesOf J).card:ℝ)*(tolerance φ eps)^2≤5*∑ i,((live (G i)).card:ℝ) := by
  have hp : 0<tolerance φ eps := by unfold tolerance; positivity
  have ht : tolerance φ eps≤1 := by
    have hh := mul_le_mul_of_nonneg_left (show φ^2≤1 by nlinarith) he.le
    unfold tolerance
    linarith only [hh,he']
  choose F hf hs ha hk using fun i => sparse_size (hg i) hp ht
  exact ⟨∑ i,F i,⟨sum_graph hf,sum_supported hg hs,sum_approx ha,
    uniform_rate hc hg hf hφ hu he.le ha⟩,sum_budget hk⟩

#print axioms scalar_sum
#print axioms sum_approx
#print axioms sparse_pieces
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n k : ℕ} {G : Weights n} {φ eps δ : ℝ}

theorem sparse_clusters {ι : Type} [Fintype ι] [LinearOrder ι]
    (hg : Graph G) {a : Fin n → ι} (hc : Clusters G a φ)
    (hφ : 0<φ) (hu : φ≤1) (he : 0<eps) (he' : eps≤1) :
    ∃ H,Sparsifier G H (tolerance φ eps) eps ∧
      ((edgesOf H).card:ℝ)*(tolerance φ eps)^2 ≤
       5*∑ b,((live (pieceGraph G a b)).card:ℝ) := by
  have h := sparse_pieces (piece_graph hg a) (hc.piece hg) hφ hu he he'
  rwa [piece_sum] at h

theorem few_modes_sparse (hg : Graph G) (hd : ∀ i,0<deg G i)
    (hn : 0<n) (hk : 1≤k) (hδ : 0<δ) (hu : δ≤2) (hs : GapAt G (k+1) δ)
    (he : 0<eps) (he' : eps≤1) :
    ∃ H,Sparsifier G H (tolerance (guaranteed k δ) eps) eps ∧
      ((edgesOf H).card:ℝ)*(tolerance (guaranteed k δ) eps)^2≤5*k*n := by
  obtain ⟨r,_,hr,a,hc⟩ := slow_partition hg hd hn hk hδ hu hs
  obtain ⟨h1,h2,_⟩ := guaranteed_range hk hδ hu
  obtain ⟨H,hh,hb⟩ := sparse_clusters hg hc h1 h2 he he'
  have ht := simple_budget (pieceGraph G a)
  rw [Fintype.card_fin] at ht
  refine ⟨H,hh,hb.trans ?_⟩
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left
    (ht.trans (mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hr) (Nat.cast_nonneg _))) (by norm_num)

theorem few_modes_edge_count (hg : Graph G) (hd : ∀ i,0<deg G i)
    (hn : 0<n) (hk : 1≤k) (hδ : 0<δ) (hu : δ≤2) (hs : GapAt G (k+1) δ)
    (he : 0<eps) (he' : eps≤1) :
    ∃ H,Graph H ∧ Supported G H ∧ QuantumApprox G H eps ∧
      ((edgesOf H).card:ℝ)≤5*k*n*389^2*(5*k*(k+1:ℝ))^4/(eps^2*δ^4) := by
  obtain ⟨H,hh,hb⟩ := few_modes_sparse hg hd hn hk hδ hu hs he he'
  have hx : (0:ℝ)<k := by exact_mod_cast hk
  refine ⟨H,hh.graph,hh.contained,hh.quantumError,?_⟩
  unfold tolerance guaranteed at hb
  field_simp at hb ⊢
  linarith only [hb]

#print axioms sparse_clusters
#print axioms few_modes_sparse
#print axioms few_modes_edge_count
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {ι : Type} [Fintype ι] [LinearOrder ι]
    {G : Weights n} {a : Fin n → ι} {φ eps : ℝ}

noncomputable def earlier (G : Weights n) (a : Fin n → ι) (b : ι) : Finset ι := by
  classical
  exact univ.filter fun c => c<b ∧ ∃ i j,a i=b ∧ a j=c ∧ G i j≠0

noncomputable def appears (G : Weights n) (a : Fin n → ι) (i : Fin n) :=
    univ.filter fun b => i∈live (pieceGraph G a b)

theorem appears_subset (G : Weights n) (a : Fin n → ι) (i : Fin n) :
    appears G a i ⊆ insert (a i) (earlier G a (a i)) := by
  classical
  intro b hb
  have hi := (mem_filter.mp hb).2
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  have he : min (a i) (a j)=b := by
    by_contra hh
    simp [pieceGraph,hh] at hj
  have hn : G i j≠0 := by
    simpa [pieceGraph,he] using hj
  rw [mem_insert]
  rcases le_or_gt (a i) (a j) with h|h
  · exact Or.inl (he.symm.trans (min_eq_left h))
  · have h1 := (min_eq_right h.le).symm.trans he
    exact Or.inr (mem_filter.mpr ⟨mem_univ _,h1 ▸ h,i,j,rfl,h1,hn⟩)

theorem appearances_sum (G : Weights n) (a : Fin n → ι) :
    (∑ b,((live (pieceGraph G a b)).card:ℝ))=∑ i,((appears G a i).card:ℝ) := by
  have he (s : Finset (Fin n)) :
      (s.card:ℝ)=∑ i : Fin n,if i∈s then (1:ℝ) else 0 := by simp
  simp only [he,appears]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  simp

theorem appearances_bound {D : ℕ} (hd : ∀ b,(earlier G a b).card≤D) :
    (∑ b,((live (pieceGraph G a b)).card:ℝ))≤n*(D+1:ℝ) := by
  rw [appearances_sum]
  calc
    _ ≤ ∑ _i : Fin n,((D:ℝ)+1) := by
      apply sum_le_sum
      intro i _
      have he := (card_le_card (appears_subset G a i)).trans
        ((card_insert_le _ _).trans (Nat.succ_le_succ (hd _)))
      exact_mod_cast he
    _ = _ := by simp [mul_add]

theorem sparse_degenerate {D : ℕ} (hg : Graph G) (hc : Clusters G a φ)
    (hd : ∀ b,(earlier G a b).card≤D) (hφ : 0<φ) (hu : φ≤1) (he : 0<eps) (he' : eps≤1) :
    ∃ H,Sparsifier G H (tolerance φ eps) eps ∧
      ((edgesOf H).card:ℝ)≤5*n*(D+1:ℝ)*389^2/(eps^2*φ^4) := by
  obtain ⟨H,hs,hb⟩ := sparse_clusters hg hc hφ hu he he'
  have h := hb.trans (mul_le_mul_of_nonneg_left (appearances_bound hd) (by norm_num))
  refine ⟨H,hs,?_⟩
  unfold tolerance at h
  field_simp at h ⊢
  linarith only [h]

#print axioms appears_subset
#print axioms appearances_sum
#print axioms appearances_bound
#print axioms sparse_degenerate
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G H A B : Weights n} {η eps : ℝ}

theorem empty_graph : Graph (0 : Weights n) :=
  ⟨by simp,fun _ _ => le_rfl,fun _ => rfl⟩

theorem join_graph (hg : Graph G) (hh : Graph H) : Graph (G+H) := by
  refine ⟨?_,fun i j => add_nonneg (hg.nn i j) (hh.nn i j),?_⟩
  · rw [transpose_add,hg.symm,hh.symm]
  · intro i; simp [hg.loop,hh.loop]

theorem joint_scalar (G H : Weights n) (x : Fin n → ℝ) :
    scalar (G+H) x=scalar G x+scalar H x := by
  simp only [scalar,Matrix.add_apply,add_mul,sum_add_distrib]

theorem joint_quantum (G H : Weights n) (w : Wave n) :
    energy (quantum (G+H)) w=energy (quantum G) w+energy (quantum H) w := by
  simp only [quantum_form,weighted,Matrix.add_apply,add_mul,sum_add_distrib]
  ring

theorem empty_sparse (n : ℕ) (η eps : ℝ) : Sparsifier (0 : Weights n) 0 η eps := by
  refine ⟨empty_graph,fun _ _ _ => rfl,?_,?_⟩
  · intro x; simp [scalar]
  · intro w; simp [quantum_form,weighted]

theorem join_error {x y a b s : ℝ} (h : |x-a|≤s*a) (k : |y-b|≤s*b) :
    |x+y-(a+b)|≤s*(a+b) := by
  rw [add_sub_add_comm,mul_add]
  exact (abs_add_le _ _).trans (add_le_add h k)

theorem joint_sparse (hg : Graph G) (hh : Graph H) (ha : Sparsifier G A η eps)
    (hb : Sparsifier H B η eps) : Sparsifier (G+H) (A+B) η eps := by
  refine ⟨join_graph ha.graph hb.graph,?_,?_,?_⟩
  · intro i j h
    rw [Matrix.add_apply] at h ⊢
    rw [ha.contained i j (by linarith only [h,hg.nn i j,hh.nn i j]),
      hb.contained i j (by linarith only [h,hg.nn i j,hh.nn i j]),add_zero]
  · intro x
    rw [joint_scalar,joint_scalar]
    exact join_error (ha.classicalError x) (hb.classicalError x)
  · intro w
    rw [joint_quantum,joint_quantum]
    exact join_error (ha.quantumError w) (hb.quantumError w)

theorem joint_count (G H : Weights n) :
    (edgesOf (G+H)).card≤(edgesOf G).card+(edgesOf H).card := by
  apply le_trans _ (card_union_le (edgesOf G) (edgesOf H))
  apply card_le_card
  intro z hz
  obtain ⟨ht,hn⟩ := (mem_filter.mp hz).2
  by_cases h0 : G z.1 z.2=0
  · have he : H z.1 z.2≠0 := by simpa [h0] using hn
    exact mem_union.mpr (.inr (mem_filter.mpr ⟨mem_univ _,ht,he⟩))
  exact mem_union.mpr (.inl (mem_filter.mpr ⟨mem_univ _,ht,h0⟩))

#print axioms empty_graph
#print axioms join_graph
#print axioms joint_scalar
#print axioms joint_quantum
#print axioms empty_sparse
#print axioms join_error
#print axioms joint_sparse
#print axioms joint_count
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G H : Weights n} {ω : ℝ}

noncomputable def total (G : Weights n) := ∑ i,deg G i
def Granular (G : Weights n) (ω : ℝ) : Prop := ∀ i j,G i j≠0 → ω≤G i j

theorem total_join (G H : Weights n) : total (G+H)=total G+total H := by
  simp only [total,deg,Matrix.add_apply,sum_add_distrib]

theorem total_zero : total (0 : Weights n)=0 := by simp [total,deg]

theorem total_nn (hg : Graph G) : 0≤total G := sum_nonneg fun i _ => degree_nonneg hg i

theorem total_dominates (hg : Graph G) (i j : Fin n) : G i j≤total G := by
  apply le_trans (b := deg G i)
  · exact single_le_sum (f := G i) (fun k _ => hg.nn _ k) (mem_univ j)
  exact single_le_sum (f := deg G) (fun k _ => degree_nonneg hg k) (mem_univ i)

theorem granular_small (hg : Graph G) (hw : Granular G ω) (h : total G<ω) : G=0 := by
  ext i j
  by_contra he
  exact h.not_ge ((hw i j he).trans (total_dominates hg i j))

theorem granular_empty (n : ℕ) (ω : ℝ) : Granular (0 : Weights n) ω :=
    fun _ _ he => (he rfl).elim

theorem granular_join (hh : Graph H)
    (h1 : Granular G ω) (h2 : Granular H ω) : Granular (G+H) ω := by
  intro i j he
  rw [Matrix.add_apply] at he ⊢
  by_cases hz : G i j=0
  · rw [hz,zero_add] at he ⊢; exact h2 i j he
  exact (h1 i j hz).trans (le_add_of_nonneg_right (hh.nn i j))

theorem live_mono (hs : Supported G H) : live H ⊆ live G := by
  classical
  intro i hi
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  exact vertex_live (show G i j≠0 from fun he => hj (hs i j he))

theorem live_subsum (hg : Graph G) (hh : Graph H) : live H ⊆ live (G+H) := by
  refine live_mono fun i j he => ?_
  rw [Matrix.add_apply] at he
  linarith only [hg.nn i j,hh.nn i j,he]

theorem live_point {X : Finset (Fin n)} (hp : 0<vol (deg G) X) :
    ∃ i ∈ X,i∈live G := by
  classical
  by_contra! he
  have hm : vol (deg G) X=0 := by
    apply sum_eq_zero
    intro i hi
    exact sum_eq_zero fun j _ => by
      by_contra hh
      exact he i hi (vertex_live (j := j) hh)
  exact hp.ne hm.symm

#print axioms total_join
#print axioms total_zero
#print axioms total_nn
#print axioms total_dominates
#print axioms granular_small
#print axioms granular_empty
#print axioms granular_join
#print axioms live_mono
#print axioms live_subsum
#print axioms live_point
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {ω : ℝ}

noncomputable def within (G : Weights n) (X : Finset (Fin n)) : Weights n :=
    Matrix.of fun i j => if i∈X ∧ j∈X then G i j else 0
noncomputable def across (G : Weights n) (X : Finset (Fin n)) : Weights n :=
    Matrix.of fun i j => G i j*|marker X i-marker X j|

theorem cut_join (G : Weights n) (X : Finset (Fin n)) :
    within G X+within G Xᶜ+across G X=G := by
  ext i j
  by_cases hi : i∈X <;> by_cases hj : j∈X <;> simp [within,across,marker,hi,hj]

theorem within_graph (hg : Graph G) (X : Finset (Fin n)) : Graph (within G X) := by
  refine ⟨?_,?_,?_⟩
  · ext i j
    simp only [within,transpose_apply,of_apply,and_comm,symm_at hg.symm j i]
  · intro i j
    simp only [within,of_apply]
    split
    · exact hg.nn i j
    · exact le_rfl
  · intro i; simp [within,hg.loop]

theorem across_graph (hg : Graph G) (X : Finset (Fin n)) : Graph (across G X) := by
  refine ⟨?_,fun i j => mul_nonneg (hg.nn i j) (abs_nonneg _),?_⟩
  · ext i j
    simp only [across,transpose_apply,of_apply,abs_sub_comm (marker X j),symm_at hg.symm j i]
  · intro i; simp [across]

theorem within_grain (hw : Granular G ω) (X : Finset (Fin n)) : Granular (within G X) ω := by
  intro i j
  simp only [within,of_apply]
  split
  · exact hw i j
  · exact fun he => (he rfl).elim

theorem across_grain (hw : Granular G ω) (X : Finset (Fin n)) : Granular (across G X) ω := by
  intro i j
  by_cases hi : i∈X <;> by_cases hj : j∈X <;>
    simp [across,marker,hi,hj] <;> exact hw i j

theorem within_live (G : Weights n) (X : Finset (Fin n)) :
    live (within G X) ⊆ live G ∩ X := by
  classical
  intro i hi
  obtain ⟨j,he⟩ := (mem_filter.mp hi).2
  by_cases hf : i∈X ∧ j∈X
  · exact mem_inter.mpr ⟨vertex_live (show G i j≠0 by simpa [within,hf] using he),hf.1⟩
  simp [within,hf] at he

theorem within_total (G : Weights n) (X : Finset (Fin n)) :
    total (within G X)=links G X X := by
  rw [links_marker]
  rfl

theorem across_total (hg : Graph G) (X : Finset (Fin n)) :
    total (across G X)=2*boundary G X := variation_boundary hg X

theorem volume_cut (G : Weights n) (X : Finset (Fin n)) :
    vol (deg G) X=total (within G X)+boundary G X := by
  have h := links_parts G (subset_univ X) X
  rw [show univ\X=Xᶜ by ext;simp,add_comm] at h
  rw [within_total,boundary,h]
  rfl

#print axioms cut_join
#print axioms within_graph
#print axioms across_graph
#print axioms within_grain
#print axioms across_grain
#print axioms within_live
#print axioms within_total
#print axioms across_total
#print axioms volume_cut
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {X : Finset (Fin n)} {φ : ℝ}

theorem within_count (G : Weights n) (X : Finset (Fin n)) :
    (live (within G X)).card+(live (within G Xᶜ)).card≤(live G).card := by
  have hd : Disjoint (live (within G X)) (live (within G Xᶜ)) := by
    apply disjoint_left.mpr
    intro i hi hj
    exact (mem_compl.mp (mem_inter.mp (within_live _ _ hj)).2)
      (mem_inter.mp (within_live _ _ hi)).2
  rw [←card_union_of_disjoint hd]
  exact card_le_card (union_subset ((within_live _ _).trans inter_subset_left)
    ((within_live _ _).trans inter_subset_left))

theorem less_live (h : 0<vol (deg G) Xᶜ) :
    (live (within G X)).card<(live G).card := by
  obtain ⟨i,hi,hh⟩ := live_point h
  refine card_lt_card ((ssubset_iff_of_subset ((within_live G X).trans inter_subset_left)).mpr ?_)
  exact ⟨i,hh,fun h0 => (mem_compl.mp hi) (mem_inter.mp (within_live _ _ h0)).2⟩

theorem volume_complement (G : Weights n) (X : Finset (Fin n)) :
    vol (deg G) Xᶜ+vol (deg G) X=total G := by
  rw [show Xᶜ=univ\X by ext;simp]
  exact volume_split (deg G) (subset_univ X)

theorem total_partition (G : Weights n) (X : Finset (Fin n)) :
    total (within G X)+total (within G Xᶜ)+total (across G X)=total G := by
  rw [←total_join,←total_join,cut_join]

structure PoorCut (G : Weights n) (φ : ℝ) (X : Finset (Fin n)) : Prop where
  light : 2*vol (deg G) X≤total G
  poor : boundary G X<φ*vol (deg G) X

theorem find_cut (hg : Graph G) (h : ¬HasCuts G (deg G) φ) : ∃ X,PoorCut G φ X := by
  unfold HasCuts at h
  push Not at h
  obtain ⟨X,hx,he⟩ := h
  rw [variation_boundary hg] at he
  exact ⟨X,hx,by linarith only [he]⟩

theorem PoorCut.reduces (h : PoorCut G φ X) (hg : Graph G) (hφ : 0≤φ) :
    (live (within G X)).card<(live G).card ∧
    (live (within G Xᶜ)).card<(live G).card := by
  have hp : 0<vol (deg G) X := pos_of_mul_pos_right
    ((links_nn hg X Xᶜ).trans_lt h.poor) hφ
  exact ⟨less_live (by linarith only [hp,h.light,volume_complement G X]),
    less_live (by rw [compl_compl];exact hp)⟩

theorem PoorCut.half (h : PoorCut G φ X) (hg : Graph G) :
    2*total (within G X)≤total G := by
  have hn : 0≤boundary G X := links_nn hg _ _
  linarith only [volume_cut G X,h.light,hn]

theorem PoorCut.cross (h : PoorCut G φ X) (hg : Graph G) (hu : φ≤1/2) :
    total (across G X)≤4*φ*total (within G X) := by
  rw [across_total hg]
  have he := h.poor
  rw [volume_cut G X] at he
  have hn : 0≤boundary G X := links_nn hg _ _
  linarith only [he,mul_le_mul_of_nonneg_right hu hn]

#print axioms within_count
#print axioms less_live
#print axioms volume_complement
#print axioms total_partition
#print axioms find_cut
#print axioms PoorCut.reduces
#print axioms PoorCut.half
#print axioms PoorCut.cross
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n J : ℕ} {G : Weights n} {ω φ eps : ℝ}

def Stage (G : Weights n) (ω φ eps : ℝ) (J : ℕ) : Prop :=
    ∃ P R H : Weights n, P+R=G ∧ Graph P ∧ Graph R ∧ Granular R ω ∧
      total R≤4*φ*J*total G ∧ Sparsifier P H (tolerance φ eps) eps ∧
      ((edgesOf H).card:ℝ)*(tolerance φ eps)^2≤5*(live G).card

theorem stage_zero (n J : ℕ) (ω φ eps : ℝ) : Stage (0:Weights n) ω φ eps J := by
  refine ⟨0,0,0,zero_add _,empty_graph,empty_graph,granular_empty _ _,?_,empty_sparse _ _ _,?_⟩
  · simp [total_zero]
  · simp [edgesOf]

theorem stage_good (hg : Graph G) (hc : HasCuts G (deg G) φ)
    (hφ : 0<φ) (hu : φ≤1) (he : 0<eps) (he' : eps≤1) (ω : ℝ) (J : ℕ) :
    Stage G ω φ eps J := by
  rcases (total_nn hg).eq_or_lt with hz|hp
  · have h0 : G=0 := by
      ext i j
      exact le_antisymm ((total_dominates hg i j).trans hz.ge) (hg.nn i j)
    rw [h0]
    exact stage_zero _ _ _ _ _
  let c : Piece G φ := ⟨univ,fun i _ _ => Or.inl (mem_univ i),G,deg G,
    fun _ _ => le_rfl,⟨hg,fun _ => le_rfl,hp⟩,fun _ _ => le_rfl,hc⟩
  obtain ⟨H,hH,hb⟩ := sparse_pieces (fun _ : Unit => hg) (fun _ => c) hφ hu he he'
  refine ⟨G,0,H,add_zero _,hg,empty_graph,granular_empty _ _,?_,by simpa using hH,?_⟩
  · rw [total_zero]
    positivity
  simpa using hb

theorem stage_join {X : Finset (Fin n)} (hg : Graph G) (hw : Granular G ω)
    (hφ : 0<φ) (hu : φ≤1/2) (hx : PoorCut G φ X)
    (ha : Stage (within G X) ω φ eps J)
    (hb : Stage (within G Xᶜ) ω φ eps (J+1)) : Stage G ω φ eps (J+1) := by
  obtain ⟨P,R,H,h1,hp,hr,hr',hrm,hh,hb1⟩ := ha
  obtain ⟨Q,S,I,h2,hq,hs,hs',hsm,hi,hb2⟩ := hb
  have hc := across_graph hg X
  refine ⟨P+Q,R+S+across G X,H+I,?_,join_graph hp hq,join_graph (join_graph hr hs) hc,
    granular_join hc (granular_join hs hr' hs') (across_grain hw X),?_,
    joint_sparse hp hq hh hi,?_⟩
  · rw [←add_assoc,add_add_add_comm P Q R S,h1,h2,cut_join]
  · rw [total_join,total_join,Nat.cast_add,Nat.cast_one,←total_partition G X]
    have hn := mul_nonneg (show (0:ℝ)≤4*φ*(J+1:ℝ) by positivity) (total_nn hc)
    push_cast at hsm
    linarith only [hrm,hsm,hx.cross hg hu,hn]
  · have hle := mul_le_mul_of_nonneg_right
      (Nat.cast_le (α := ℝ) |>.mpr (joint_count H I)) (sq_nonneg (tolerance φ eps))
    rw [Nat.cast_add] at hle
    have hsum := Nat.cast_le (α := ℝ) |>.mpr (within_count G X)
    rw [Nat.cast_add] at hsum
    linarith only [hle,hsum,hb1,hb2]

#print axioms stage_zero
#print axioms stage_good
#print axioms stage_join
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n J K : ℕ} {G : Weights n} {ω φ eps : ℝ}

theorem stage_exists (hg : Graph G) (hw : Granular G ω)
    (hφ : 0<φ) (hu : φ≤1/2) (he : 0<eps) (he' : eps≤1)
    (hm : total G<2^J*ω) : Stage G ω φ eps J := by
  induction k : (live G).card using Nat.strong_induction_on generalizing G J with
  | _ k ih =>
    by_cases hc : HasCuts G (deg G) φ
    · exact stage_good hg hc hφ (by linarith only [hu]) he he' ω J
    obtain ⟨X,hx⟩ := find_cut hg hc
    obtain ⟨ha,hb⟩ := hx.reduces hg hφ.le
    rw [k] at ha hb
    cases J with
    | zero =>
      rw [pow_zero,one_mul] at hm
      rw [granular_small hg hw hm]
      exact stage_zero _ _ _ _ _
    | succ J =>
      have hs : total (within G X)<2^J*ω := by
        rw [pow_succ] at hm
        linarith only [hx.half hg,hm]
      have ht : total (within G Xᶜ)<2^(J+1)*ω := by
        linarith only [hm,total_partition G X,total_nn (within_graph hg X),total_nn (across_graph hg X)]
      apply stage_join hg hw hφ hu hx
      · exact ih _ ha (within_graph hg X) (within_grain hw X) hs rfl
      · exact ih _ hb (within_graph hg Xᶜ) (within_grain hw Xᶜ) ht rfl

noncomputable def cutRate (K : ℕ) : ℝ := 1/(8*K)

theorem rate_good (hk : 0<K) : 0<cutRate K ∧ cutRate K≤1/2 ∧ 4*cutRate K*K=1/2 := by
  have h1 : (1:ℝ)≤K := by exact_mod_cast hk
  unfold cutRate
  refine ⟨by positivity,?_,?_⟩
  · rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith only [h1]
  field_simp
  ring

theorem stage_weaken (h : Stage G ω φ eps J) (hg : Graph G) (hφ : 0≤φ) (hj : J≤K) :
    Stage G ω φ eps K := by
  obtain ⟨P,R,H,h1,hp,hr,hw,hm,hh,hc⟩ := h
  refine ⟨P,R,H,h1,hp,hr,hw,hm.trans ?_,hh,hc⟩
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hj) (by positivity)) (total_nn hg)

#print axioms stage_exists
#print axioms rate_good
#print axioms stage_weaken
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n J K : ℕ} {G : Weights n} {ω eps : ℝ}

theorem range_steps (hg : Graph G) (hw : Granular G ω)
    (he : 0<eps) (he' : eps≤1) (hk : 0<K) (hj : J≤K) (hm : total G<2^J*ω) :
    ∃ H,Sparsifier G H (tolerance (cutRate K) eps) eps ∧
      ((edgesOf H).card:ℝ)*(tolerance (cutRate K) eps)^2≤5*J*(live G).card := by
  induction J generalizing G with
  | zero =>
    rw [pow_zero,one_mul] at hm
    rw [granular_small hg hw hm]
    exact ⟨0,empty_sparse _ _ _,by simp [edgesOf]⟩
  | succ J ih =>
    obtain ⟨h1,h2,h3⟩ := rate_good hk
    have hs := stage_exists hg hw h1 h2 he he' hm
    obtain ⟨P,R,H,h0,hp,hr,hr',hrm,hh,hc⟩ := stage_weaken hs hg h1.le hj
    rw [h3] at hrm
    rw [pow_succ] at hm
    have hu : total R<2^J*ω := by linarith only [hrm,hm]
    obtain ⟨I,hi,hk'⟩ := ih hr hr' (Nat.le_of_succ_le hj) hu
    have ha := joint_sparse hp hr hh hi
    rw [h0] at ha
    have hl := card_le_card (live_subsum hp hr)
    rw [h0] at hl
    have hv := mul_le_mul_of_nonneg_left
      (Nat.cast_le (α := ℝ) |>.mpr hl) (show (0:ℝ)≤5*J by positivity)
    have ht := mul_le_mul_of_nonneg_right (Nat.cast_le (α := ℝ) |>.mpr (joint_count H I))
      (sq_nonneg (tolerance (cutRate K) eps))
    rw [Nat.cast_add] at ht
    refine ⟨H+I,ha,?_⟩
    push_cast
    linarith only [ht,hc,hv,hk']

theorem bounded_weights (hg : Graph G) (hw : Granular G ω)
    (he : 0<eps) (he' : eps≤1) (hk : 0<K) (hm : total G<2^K*ω) :
    ∃ H,Sparsifier G H (tolerance (cutRate K) eps) eps ∧
      ((edgesOf H).card:ℝ)≤5*389^2*8^4*K^5*(live G).card/eps^2 := by
  obtain ⟨H,hs,hb⟩ := range_steps hg hw he he' hk le_rfl hm
  have hh : (0:ℝ)<K := by exact_mod_cast hk
  refine ⟨H,hs,?_⟩
  unfold tolerance cutRate at hb
  field_simp at hb ⊢
  linarith only [hb]

#print axioms range_steps
#print axioms bounded_weights
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {X : Finset (Fin n)}

def Free (G : Weights n) (X : Finset (Fin n)) : Prop :=
    ∀ i ∈ X,∀ j ∈ X,G i j=0

theorem maximal_free (hg : Graph G) :
    ∃ X ⊆ live G,Free G X ∧ ∀ i∈live G\X,∃ j∈X,G i j≠0 := by
  classical
  let S := (live G).powerset.filter (Free G)
  have hs : ∅ ∈ S := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [Free]⟩
  obtain ⟨X,hx,hm⟩ := exists_max_image S Finset.card ⟨∅,hs⟩
  obtain ⟨hh,hf⟩ := mem_filter.mp hx
  have hu := mem_powerset.mp hh
  refine ⟨X,hu,hf,?_⟩
  intro i hi
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hi
  by_contra! he
  have h0 : Free G (insert i X) := by
    intro j hjo k hko
    rcases mem_insert.mp hjo with rfl|hj <;> rcases mem_insert.mp hko with rfl|hk
    · exact hg.loop _
    · exact he _ hk
    · exact (symm_at hg.symm _ _).trans (he _ hj)
    · exact hf _ hj _ hk
  have ht := hm _ (mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ha hu),h0⟩)
  rw [card_insert_of_notMem hb] at ht
  omega

theorem many_neighbors (hg : Graph G) :
    ∃ X ⊆ live G,(live G).card≤2*X.card ∧ ∀ i∈X,∃ j,j∉X ∧ G i j≠0 := by
  classical
  obtain ⟨C,hc,hf,he⟩ := maximal_free hg
  have hh := card_sdiff_add_card_eq_card hc
  by_cases h : (live G).card≤2*C.card
  · refine ⟨C,hc,h,?_⟩
    intro i hi
    obtain ⟨j,hj⟩ := (mem_filter.mp (hc hi)).2
    exact ⟨j,fun h0 => hj (hf i hi j h0),hj⟩
  refine ⟨live G\C,sdiff_subset,by omega,?_⟩
  intro i hi
  obtain ⟨j,hj,hk⟩ := he i hi
  exact ⟨j,fun h0 => (mem_sdiff.mp h0).2 hj,hk⟩

structure Collapse (G : Weights n) (X : Finset (Fin n)) (p : Fin n → Fin n) : Prop where
  inside : X ⊆ live G
  many : (live G).card≤2*X.card
  avoids : ∀ i,p i∉X
  near : ∀ i,p i=i ∨ G i (p i)≠0

theorem find_collapse (hg : Graph G) : ∃ X p,Collapse G X p := by
  classical
  obtain ⟨X,hx,hm,hs⟩ := many_neighbors hg
  have he (i : Fin n) : ∃ j,j∉X ∧ (j=i ∨ G i j≠0) := by
    by_cases hi : i∈X
    · obtain ⟨j,hj,hk⟩ := hs i hi
      exact ⟨j,hj,.inr hk⟩
    exact ⟨i,hi,.inl rfl⟩
  choose p hp hq using he
  exact ⟨X,p,hx,hm,hp,hq⟩

#print axioms maximal_free
#print axioms many_neighbors
#print axioms find_collapse
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G H : Weights n} {ω : ℝ}

noncomputable def charge (G E : Weights n) := ∑ i,∑ j,G i j*E i j
noncomputable def pull (p : Fin n → Fin n) (E : Weights n) : Weights n :=
    Matrix.of fun i j => E (p i) (p j)
noncomputable def groupAll (p : Fin n → Fin n) (G : Weights n) : Weights n :=
    Matrix.of fun i j => links G (group p i) (group p j)
noncomputable def squash (p : Fin n → Fin n) (G : Weights n) := unloop (groupAll p G)

theorem charge_join (G H E : Weights n) :
    charge (G+H) E=charge G E+charge H E := by
  simp only [charge,Matrix.add_apply,add_mul,sum_add_distrib]

theorem group_charge (p : Fin n → Fin n) (G E : Weights n) :
    charge (groupAll p G) E=charge G (pull p E) := by
  have he (i j) :
      groupAll p G i j*E i j=∑ x∈group p i,∑ y∈group p j,G x y*E (p x) (p y) := by
    simp only [groupAll,of_apply,links,sum_mul]
    exact sum_congr rfl fun x hx => sum_congr rfl fun y hy => by
      rw [(mem_group p i x).mp hx,(mem_group p j y).mp hy]
  simp only [charge,he,pull,of_apply]
  let f (x y) := G x y*E (p x) (p y)
  rw [←sum_fiberwise univ p (fun x => ∑ y,f x y)]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun x _ => sum_fiberwise _ p (f x)

theorem squash_charge (p : Fin n → Fin n) (G : Weights n) {E : Weights n}
    (he : ∀ i,E i i=0) : charge (squash p G) E=charge G (pull p E) := by
  rw [←group_charge]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  by_cases h : i=j
  · subst j; simp [he]
  simp [squash,unloop,h]

theorem squash_graph (hg : Graph G) (p : Fin n → Fin n) : Graph (squash p G) := by
  apply graph_clean
  · ext i j
    exact links_symm hg (group p j) (group p i)
  exact fun i j => links_nn hg (group p i) (group p j)

theorem squash_zero (p : Fin n → Fin n) : squash p (0:Weights n)=0 := by
  ext i j; simp [squash,groupAll,unloop,links]

theorem squash_join (p : Fin n → Fin n) (G H : Weights n) :
    squash p (G+H)=squash p G+squash p H := by
  ext i j
  by_cases h : i=j <;> simp [squash,unloop,groupAll,links,h,sum_add_distrib]

theorem squash_total (hg : Graph G) (p : Fin n → Fin n) :
    total (squash p G)≤total G := by
  let I : Weights n := Matrix.of fun _ _ => 1
  have hh : total (groupAll p G)=total G := by
    simpa only [charge,I,pull,of_apply,mul_one,total,deg] using group_charge p G I
  rw [←hh]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  simp only [squash,unloop,of_apply]
  split
  · exact links_nn hg (group p i) (group p j)
  exact le_rfl

#print axioms charge_join
#print axioms group_charge
#print axioms squash_charge
#print axioms squash_graph
#print axioms squash_zero
#print axioms squash_join
#print axioms squash_total
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G A B : Weights n} {ω : ℝ} {p : Fin n → Fin n} {X : Finset (Fin n)}

theorem squash_witness {i j : Fin n} (h : squash p G i j≠0) :
    ∃ x y,p x=i ∧ p y=j ∧ G x y≠0 := by
  by_contra! he
  apply h
  simp only [squash,unloop,groupAll,of_apply]
  split
  · rfl
  exact sum_eq_zero fun x hx => sum_eq_zero fun y hy =>
    he x y ((mem_group p i x).mp hx) ((mem_group p j y).mp hy)

theorem squash_grain (hg : Graph G) (hw : Granular G ω) (p : Fin n → Fin n) :
    Granular (squash p G) ω := by
  intro i j he
  have hn : i≠j := by
    intro h; subst j; exact he ((squash_graph hg p).loop _)
  obtain ⟨x,y,hx,hy,h⟩ := squash_witness he
  simp only [squash,unloop,ite_eq_right hn,groupAll,of_apply,links]
  apply (hw _ _ h).trans
  apply le_trans (b := ∑ k∈group p j,G x k)
  · exact single_le_sum (f := G x) (fun k _ => hg.nn x k) ((mem_group p j y).mpr hy)
  exact single_le_sum (f := fun u => ∑ k∈group p j,G u k)
    (fun u _ => sum_nonneg (fun v _ => hg.nn u v)) ((mem_group p i x).mpr hx)

theorem Collapse.shrinks (hc : Collapse A X p) (ha : Graph A) (hb : Graph B) :
    live (squash p B) ⊆ live (A+B)\X := by
  classical
  intro i hi
  obtain ⟨j,hj⟩ := (mem_filter.mp hi).2
  obtain ⟨x,y,hx,_,h⟩ := squash_witness hj
  subst i
  refine mem_sdiff.mpr ⟨?_,hc.avoids x⟩
  rcases hc.near x with e|e
  · rw [e]
    exact live_subsum ha hb (vertex_live h)
  have hh := vertex_live (show A (p x) x≠0 by rw [symm_at ha.symm]; exact e)
  rw [add_comm]
  exact live_subsum hb ha hh

theorem Collapse.budget (hc : Collapse A X p) (ha : Graph A) (hb : Graph B) :
    (live A).card+2*(live (squash p B)).card ≤ 2*(live (A+B)).card := by
  have hh : X ⊆ live (A+B) := hc.inside.trans (by rw [add_comm]; exact live_subsum hb ha)
  have h1 := card_sdiff_add_card_eq_card hh
  have h2 := card_le_card (hc.shrinks ha hb)
  have h3 := hc.many
  omega

theorem live_pos (ha : A≠0) : 0<(live A).card := by
  by_contra! he
  have hz := card_eq_zero.mp (Nat.eq_zero_of_le_zero he)
  apply ha
  ext i j
  by_contra hh
  have hi := vertex_live (show A i j≠0 from hh)
  rw [hz] at hi
  exact notMem_empty _ hi

#print axioms squash_witness
#print axioms squash_grain
#print axioms Collapse.shrinks
#print axioms Collapse.budget
#print axioms live_pos
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G E : Weights n} {ι : Type}

noncomputable def along (G : Weights n) (z : Ordered n) := G z.1 z.2

theorem charge_pairs (G E : Weights n) :
    charge G E=∑ z,along G z*along E z := by
  simp only [Fintype.sum_prod_type,along,charge]

theorem charge_set (s : Finset ι) (W : ι → Weights n) (E : Weights n) :
    charge (∑ i∈s,W i) E=∑ i∈s,charge (W i) E := by
  simp only [charge_pairs,along,Matrix.sum_apply,sum_mul]
  exact sum_comm

theorem half_charge (hg : Graph G) (he : Eᵀ=E) :
    charge G E=2*∑ z∈edgesOf G,along G z*along E z := by
  let f (i j) := if i<j ∧ G i j≠0 then G i j*E i j else 0
  have hf (i j) : G i j*E i j=f i j+f j i := by
    rcases lt_trichotomy i j with h|h|h
    · by_cases h0 : G i j=0
      · simp [f,h0,not_lt.mpr h.le]
      · simp [f,h,h0,not_lt.mpr h.le]
    · subst j; simp [f,hg.loop]
    · by_cases h0 : G j i=0
      · simp [f,h0,not_lt.mpr h.le,symm_at hg.symm i j]
      · simp [f,h,h0,not_lt.mpr h.le,symm_at hg.symm i j,symm_at he i j]
  rw [charge,edgesOf,sum_filter,Fintype.sum_prod_type]
  change (∑ i,∑ j,G i j*E i j)=2*∑ i,∑ j,f i j
  simp only [hf,sum_add_distrib]
  rw [sum_comm (f := fun i j => f j i),two_mul]

noncomputable def singleEdge (z : Ordered n) (w : ℝ) : Weights n :=
    Matrix.of fun i j => (if z=(i,j) then w else 0)+(if z=(j,i) then w else 0)

theorem single_charge (z : Ordered n) (w : ℝ) (he : Eᵀ=E) :
    charge (singleEdge z w) E=2*(w*along E z) := by
  rw [charge_pairs]
  change (∑ a : Ordered n,((if z=a then w else 0)+(if z=a.swap then w else 0))*along E a)=_
  simp only [add_mul,sum_add_distrib,ite_mul,zero_mul]
  have hr : (∑ a : Ordered n,if z=a.swap then w*along E a else 0)=w*along E z := by
    rw [sum_eq_single z.swap]
    · simp [along,symm_at he z.2 z.1]
    · intro a _ h
      exact ite_eq_right (fun h0 => h (by rw [h0,Prod.swap_swap]))
    · simp
  rw [hr,sum_ite_eq,ite_eq_left (mem_univ _),two_mul]

#print axioms charge_pairs
#print axioms charge_set
#print axioms half_charge
#print axioms single_charge
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G E H : Weights n} {p : Fin n → Fin n}

theorem single_graph {z : Ordered n} (hz : z.1≠z.2) {w : ℝ} (hw : 0≤w) :
    Graph (singleEdge z w) := by
  constructor
  · ext i j; simp [singleEdge,add_comm]
  · intro i j
    simp only [singleEdge,of_apply]
    split_ifs <;> first | exact add_nonneg hw hw | simp [hw]
  · intro i
    have he : z≠(i,i) := by intro e; exact hz (by rw [e])
    simp [singleEdge,he]

theorem single_supported {z : Ordered n} (hg : Graph G) (hz : along G z≠0) (w : ℝ) :
    Supported G (singleEdge z w) := by
  intro i j h
  have he : z≠(i,j) := by intro e; exact hz (by rw [e];exact h)
  have hf : z≠(j,i) := by intro e; exact hz (by rw [e];exact (symm_at hg.symm j i).trans h)
  simp [singleEdge,he,hf]

theorem single_count (z : Ordered n) (w : ℝ) : (edgesOf (singleEdge z w)).card≤1 := by
  apply card_le_one.mpr
  have hm (v : Ordered n) (h : v∈edgesOf (singleEdge z w)) : v=forgetOrder z := by
    obtain ⟨a,b⟩ := v
    obtain ⟨he,hn⟩ := (mem_filter.mp h).2
    change a<b at he
    by_cases h1 : z=(a,b)
    · rw [h1]; simp [forgetOrder,min_eq_left he.le,max_eq_right he.le]
    by_cases h2 : z=(b,a)
    · rw [h2]; simp [forgetOrder,min_eq_right he.le,max_eq_left he.le]
    exact (hn (by simp [singleEdge,h1,h2])).elim
  exact fun x hx y hy => (hm x hx).trans (hm y hy).symm

theorem choose_lift (hs : Supported (squash p G) H) (z : edgesOf H) :
    ∃ e : Ordered n,p e.1=z.val.1 ∧ p e.2=z.val.2 ∧ along G e≠0 := by
  have he := (mem_filter.mp z.property).2.2
  obtain ⟨x,y,hx,hy,hm⟩ := squash_witness
    (show squash p G z.val.1 z.val.2≠0 from fun h => he (hs _ _ h))
  exact ⟨(x,y),hx,hy,hm⟩

theorem pull_symm (p : Fin n → Fin n) (he : Eᵀ=E) : (pull p E)ᵀ=pull p E := by
  ext i j
  exact symm_at he (p j) (p i)

#print axioms single_graph
#print axioms single_supported
#print axioms single_count
#print axioms choose_lift
#print axioms pull_symm
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G H J : Weights n} {p : Fin n → Fin n}

def Lifted (p : Fin n → Fin n) (H J : Weights n) : Prop :=
    ∀ E : Weights n,Eᵀ=E → charge J (pull p E)=charge H E

theorem lift_graph (hg : Graph G) (hh : Graph H) (hs : Supported (squash p G) H) :
    ∃ J,Graph J ∧ Supported G J ∧ (edgesOf J).card≤(edgesOf H).card ∧ Lifted p H J := by
  classical
  choose e h1 h2 h3 using choose_lift hs
  let W (z : edgesOf H) := singleEdge (e z) (along H z.val)
  have he (z : edgesOf H) : (e z).1≠(e z).2 := by
    intro h
    have hz := (mem_filter.mp z.property).2.1
    exact hz.ne ((h1 z).symm.trans ((congrArg p h).trans (h2 z)))
  have hw (z : edgesOf H) : Graph (W z) := single_graph (he z) (hh.nn z.val.1 z.val.2)
  refine ⟨∑ z,W z,sum_graph hw,?_,?_,?_⟩
  · intro i j hi
    rw [Matrix.sum_apply]
    exact sum_eq_zero fun z _ => single_supported hg (h3 z) _ i j hi
  · apply (sum_edge_count W).trans
    have ht := sum_le_sum (s := univ) (fun z _ => single_count (e z) (along H z.val))
    simpa only [W,sum_const,card_univ,Fintype.card_coe,smul_eq_mul,mul_one] using ht
  · intro E hE
    rw [charge_set,half_charge hh hE]
    have ht (z : edgesOf H) : charge (W z) (pull p E)=
        2*(along H z.val*along E z.val) := by
      unfold W
      rw [single_charge _ _ (pull_symm p hE)]
      simp only [along,pull,of_apply,h1 z,h2 z]
    simp only [ht,←mul_sum]
    exact congrArg (fun x : ℝ => 2*x)
      (sum_attach (edgesOf H) (fun z => along H z*along E z))

theorem Lifted.total_eq (h : Lifted p H J) : total J=total H := by
  let I : Weights n := Matrix.of fun _ _ => 1
  have he : Iᵀ=I := by ext; rfl
  simpa only [I,charge,pull,of_apply,mul_one,total,deg] using h I he

theorem approx_budget (hg : Graph G) (hh : Graph H) {η : ℝ} (hu : η≤1)
    (ha : approximates G H η) : total H≤2*total G := by
  rw [total,total,mul_sum]
  refine sum_le_sum fun i _ => ?_
  have he := (abs_le.mp (degree_error hg hh ha i)).2
  linarith only [he,mul_le_mul_of_nonneg_right hu (degree_nonneg hg i)]

#print axioms lift_graph
#print axioms Lifted.total_eq
#print axioms approx_budget
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G H E : Weights n}

structure Test (E : Weights n) : Prop where
  symm : Eᵀ=E
  nn : ∀ i j,0≤E i j
  diag : ∀ i,E i i=0
  route : ∀ i j k,∀ t : ℝ,0<t → E i j≤(1+t)*E i k+(1+1/t)*E k j

def Compares (G H E : Weights n) (r : ℝ) : Prop :=
    |charge H E-charge G E|≤r*charge G E

theorem charge_nn (hg : Graph G) (he : Test E) : 0≤charge G E :=
    sum_nonneg fun i _ => sum_nonneg fun j _ => mul_nonneg (hg.nn i j) (he.nn i j)

theorem charge_upper (hg : Graph G) (he : Test E) (i j : Fin n) :
    G i j*E i j≤charge G E := by
  have ht (u v : Fin n) : 0≤G u v*E u v := mul_nonneg (hg.nn u v) (he.nn u v)
  refine le_trans (b := ∑ k,G i k*E i k) ?_ ?_
  · exact single_le_sum (f := fun k => G i k*E i k) (fun k _ => ht i k) (mem_univ j)
  exact single_le_sum (f := fun u => ∑ k,G u k*E u k) (fun u _ => sum_nonneg
    fun k _ => ht u k) (mem_univ i)

noncomputable def scalarTest (x : Fin n → ℝ) : Weights n := Matrix.of fun i j => (x i-x j)^2

theorem scalar_test (x : Fin n → ℝ) : Test (scalarTest x) := by
  refine ⟨?_,fun _ _ => sq_nonneg _,?_,?_⟩
  · ext i j
    simp only [transpose_apply,scalarTest,of_apply]
    ring
  · intro i; simp [scalarTest]
  · intro i j k t ht
    simp only [scalarTest,of_apply]
    field_simp
    linarith only [sq_nonneg (t*(x i-x k)-(x k-x j))]

noncomputable def exchangeTest (w : Wave n) : Weights n :=
    Matrix.of fun i j => cost i j (realPart w)+cost i j (imagPart w)

theorem exchange_test (w : Wave n) : Test (exchangeTest w) := by
  refine ⟨?_,fun i j => add_nonneg (cost_nonneg i j _) (cost_nonneg i j _),?_,?_⟩
  · ext i j
    simp only [exchangeTest,of_apply,transpose_apply,cost_reverse j i]
  · intro i; simp [exchangeTest,cost_self]
  · intro i j k t ht
    have he (f : State n) : cost i j f≤(1+t)*cost i k f+(1+1/t)*cost k j f := by
      have hh := path_two f i j k 1 t (by norm_num) ht
      field_simp at hh ⊢
      linarith only [hh]
    simp only [exchangeTest,of_apply]
    linarith only [he (realPart w),he (imagPart w)]

theorem exchange_value (G : Weights n) (w : Wave n) :
    charge G (exchangeTest w)=2*energy (quantum G) w := by
  simp only [charge,exchangeTest,of_apply,mul_add,sum_add_distrib,quantum_form,weighted]
  ring

theorem compares_quantum {r : ℝ} (w : Wave n) : Compares G H (exchangeTest w) r ↔
    |energy (quantum H) w-energy (quantum G) w|≤r*energy (quantum G) w := by
  rw [Compares,exchange_value,exchange_value,←mul_sub,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
  constructor <;> intro h <;> linarith only [h]

#print axioms charge_nn
#print axioms charge_upper
#print axioms scalar_test
#print axioms exchange_test
#print axioms exchange_value
#print axioms compares_quantum
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {A E : Weights n} {ω t : ℝ}
    {X : Finset (Fin n)} {p : Fin n → Fin n}

theorem short_route (he : Test E) (ht : 0<t) (hu : t≤1) (i j k l : Fin n) :
    E i j≤(1+3*t)*E k l+(4/t)*(E i k+E j l) := by
  have h1 := he.route i j l t ht
  have h2 := he.route l i k t ht
  rw [symm_at he.symm l i,symm_at he.symm l k,symm_at he.symm k i] at h2
  rw [symm_at he.symm l j] at h1
  have hx : (1+t)*(1+t)≤1+3*t := by nlinarith
  have hy : (1+t)*(1+1/t)≤4/t := by
    field_simp
    nlinarith
  have hz : 1+1/t≤4/t := by
    field_simp
    linarith
  have v := mul_le_mul_of_nonneg_left h2 (show 0≤1+t by positivity)
  linarith only [h1,v,mul_le_mul_of_nonneg_right hx (he.nn k l),
    mul_le_mul_of_nonneg_right hy (he.nn i k),mul_le_mul_of_nonneg_right hz (he.nn j l)]

theorem movement (hg : Graph A) (he : Test E) (hc : Collapse A X p)
    (hw : Granular A ω) (hω : 0<ω) (i : Fin n) : E i (p i)≤charge A E/ω := by
  rw [le_div_iff₀ hω,mul_comm]
  rcases hc.near i with hi|hi
  · rw [hi,he.diag,mul_zero]
    exact charge_nn hg he
  exact (mul_le_mul_of_nonneg_right (hw i _ hi) (he.nn _ _)).trans
    (charge_upper hg he i (p i))

theorem move_pair (hg : Graph A) (he : Test E) (hc : Collapse A X p)
    (hw : Granular A ω) (hω : 0<ω) (ht : 0<t) (hu : t≤1) (i j : Fin n) :
    |E i j-E (p i) (p j)|≤3*t*E (p i) (p j)+(8/t)*(charge A E/ω) ∧
    |E (p i) (p j)-E i j|≤3*t*E i j+(8/t)*(charge A E/ω) := by
  have h1 := short_route he ht hu i j (p i) (p j)
  have h2 := short_route he ht hu (p i) (p j) i j
  rw [symm_at he.symm (p i) i,symm_at he.symm (p j) j] at h2
  have hm := mul_le_mul_of_nonneg_left (add_le_add (movement hg he hc hw hω i)
    (movement hg he hc hw hω j)) (show (0:ℝ)≤4/t by positivity)
  have hn := mul_nonneg (show 0≤4/t by positivity) (div_nonneg (charge_nn hg he) hω.le)
  have h5 := mul_nonneg ht.le (he.nn i j)
  have h6 := mul_nonneg ht.le (he.nn (p i) (p j))
  rw [abs_le,abs_le,show 8/t=2*(4/t) by ring]
  rcases le_total (E i j) (E (p i) (p j)) with h|h <;>
    have h4 := mul_le_mul_of_nonneg_left h (show 0≤3*t by positivity) <;>
    constructor <;> constructor <;> linarith only [h1,h2,hm,h4,hn,h5,h6,h]

#print axioms short_route
#print axioms movement
#print axioms move_pair
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G A E F : Weights n} {t c ω : ℝ}
    {X : Finset (Fin n)} {p : Fin n → Fin n}

theorem sum_movement (hg : Graph G)
    (h : ∀ i j,|E i j-F i j|≤3*t*F i j+c) :
    |charge G E-charge G F| ≤ 3*t*charge G F+total G*c := by
  have hs : |charge G E-charge G F|≤∑ i,∑ j,G i j*(3*t*F i j+c) := by
    simp only [charge,←sum_sub_distrib,←mul_sub]
    apply (abs_sum_le_sum_abs _ _).trans
    refine sum_le_sum fun i _ => (abs_sum_le_sum_abs _ _).trans ?_
    refine sum_le_sum fun j _ => ?_
    rw [abs_mul,abs_of_nonneg (hg.nn i j)]
    exact mul_le_mul_of_nonneg_left (h i j) (hg.nn i j)
  simp only [mul_add,sum_add_distrib,←sum_mul] at hs
  apply hs.trans_eq
  simp only [charge,total,deg,mul_sum,mul_left_comm _ (3*t)]

theorem move_charge (hg : Graph G) (ha : Graph A) (he : Test E) (hc : Collapse A X p)
    (hw : Granular A ω) (hω : 0<ω) (ht : 0<t) (hu : t≤1) (hb : total G≤2*t^2*ω) :
    |charge G E-charge G (pull p E)|≤3*t*charge G (pull p E)+16*t*charge A E ∧
    |charge G (pull p E)-charge G E|≤3*t*charge G E+16*t*charge A E := by
  have hn := charge_nn ha he
  have hm : total G*(8/t*(charge A E/ω))≤16*t*charge A E := by
    apply le_trans (mul_le_mul_of_nonneg_right hb (show 0≤8/t*(charge A E/ω) by positivity))
    field_simp
    linarith
  constructor
  · have hx := sum_movement (E := E) (F := pull p E) hg
      (fun i j => (move_pair ha he hc hw hω ht hu i j).1)
    exact hx.trans (add_le_add le_rfl hm)
  · have hx := sum_movement (E := pull p E) (F := E) hg
      (fun i j => (move_pair ha he hc hw hω ht hu i j).2)
    exact hx.trans (add_le_add le_rfl hm)

theorem error_chain {a g h x y r t : ℝ} (ha : 0≤a) (hg : 0≤g) (hx : 0≤x)
    (ht : 0<t) (hu : t≤1/16) (h0 : 0≤r) (hr : r≤1)
    (h1 : |x-g|≤3*t*g+16*t*a) (h2 : |y-x|≤r*x)
    (h3 : |h-y|≤3*t*y+16*t*a) :
    |h-g|≤(r+64*t)*g+64*t*a := by
  have h4 : x≤2*g+a := by
    linarith only [(abs_le.mp h1).2,mul_le_mul_of_nonneg_right hu hg,
      mul_le_mul_of_nonneg_right hu ha,hg]
  have h5 : y≤4*g+2*a := by
    linarith only [(abs_le.mp h2).2,mul_le_mul_of_nonneg_right hr hx,h4]
  have h6 := mul_le_mul_of_nonneg_left h5 ht.le
  have h7 : r*x≤r*g+(3*t*g+16*t*a) := by
    have he := mul_le_mul_of_nonneg_left (abs_le.mp h1).2 h0
    have hz := mul_le_mul_of_nonneg_right hr (show 0≤3*t*g+16*t*a by positivity)
    linarith only [he,hz]
  rw [abs_le]
  constructor <;> linarith only [h7,h6,(abs_le.mp h1).1,(abs_le.mp h1).2,(abs_le.mp h2).1,
      (abs_le.mp h2).2,(abs_le.mp h3).1,(abs_le.mp h3).2,mul_nonneg ht.le hg,mul_nonneg ht.le ha]

#print axioms sum_movement
#print axioms move_charge
#print axioms error_chain
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {A B H F J E : Weights n} {t r s ω : ℝ}
    {X : Finset (Fin n)} {p : Fin n → Fin n}

theorem joined_supported (ha : Graph A) (hb : Graph B)
    (hf : Supported A F) (hj : Supported B J) : Supported (A+B) (F+J) := by
  intro i j h
  rw [Matrix.add_apply] at h ⊢
  rw [hf i j (by linarith only [h,ha.nn i j,hb.nn i j]),
    hj i j (by linarith only [h,ha.nn i j,hb.nn i j]),add_zero]

theorem compares_relax (ha : Graph A) (he : Test E) (h : Compares A F E s) (hr : s≤r) :
    Compares A F E r := h.trans (mul_le_mul_of_nonneg_right hr (charge_nn ha he))

theorem lift_error (ha : Graph A) (hb : Graph B) (hj : Graph J)
    (he : Test E) (hc : Collapse A X p) (hw : Granular A ω)
    (hω : 0<ω) (ht : 0<t) (hu : t≤1/16) (hr : 0≤r) (hr' : r≤1)
    (hm : total B≤t^2*ω) (hl : Lifted p H J) (hj' : total J≤2*total B)
    (h1 : Compares A F E r) (h2 : Compares (squash p B) H E r) :
    Compares (A+B) (F+J) E (r+64*t) := by
  have h3 := (move_charge hb ha he hc hw hω ht (by linarith only [hu])
    (by linarith only [hm,total_nn hb])).2
  have h4 := (move_charge hj ha he hc hw hω ht (by linarith only [hu])
    (by linarith only [hm,hj'])).1
  rw [hl _ he.symm] at h4
  rw [←squash_charge _ _ he.diag] at h3
  have h5 := error_chain (charge_nn ha he) (charge_nn hb he)
    (charge_nn (squash_graph hb p) he) ht hu hr hr' h3 h2 h4
  rw [Compares,charge_join,charge_join,add_sub_add_comm]
  apply (abs_add_le _ _).trans
  unfold Compares at h1
  linarith only [h1,h5]

theorem lift_sparse (ha : Graph A) (hb : Graph B) (hj : Graph J) (hs : Supported B J)
    (hc : Collapse A X p) (hw : Granular A ω) (hω : 0<ω)
    (ht : 0<t) (hu : t≤1/16) (hr : 0≤r) (hr' : r≤1)
    (hm : total B≤t^2*ω) (hl : Lifted p H J)
    (h1 : Sparsifier A F r r) (h2 : Sparsifier (squash p B) H r r) :
    Sparsifier (A+B) (F+J) (r+64*t) (r+64*t) := by
  have hj' : total J≤2*total B :=
    hl.total_eq.le.trans ((approx_budget (squash_graph hb p) h2.graph hr' h2.classicalError).trans
      (mul_le_mul_of_nonneg_left (squash_total hb p) (by norm_num)))
  refine ⟨join_graph h1.graph hj,joined_supported ha hb h1.contained hs,?_,?_⟩
  · intro x
    exact lift_error ha hb hj (scalar_test x) hc hw hω ht hu hr hr' hm hl hj'
      (h1.classicalError x) (h2.classicalError x)
  · intro w
    exact (compares_quantum w).mp (lift_error ha hb hj (exchange_test w) hc hw hω ht hu hr hr'
      hm hl hj' ((compares_quantum w).mpr (h1.quantumError w))
      ((compares_quantum w).mpr (h2.quantumError w)))

theorem relax_sparse (ha : Graph A) {η eps : ℝ} (h : Sparsifier A F η eps)
    (hη : η≤r) (he : eps≤r) : Sparsifier A F r r := by
  refine ⟨h.graph,h.contained,?_,?_⟩
  · intro x
    exact compares_relax ha (scalar_test x) (h.classicalError x) hη
  · intro w
    exact (compares_quantum w).mp (compares_relax ha (exchange_test w)
      ((compares_quantum w).mpr (h.quantumError w)) he)

#print axioms joined_supported
#print axioms compares_relax
#print axioms lift_error
#print axioms lift_sparse
#print axioms relax_sparse
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n K : ℕ} {G A B : Weights n} {ω t : ℝ}

/-- Successive groups of edges separated by a factor that controls the
total weight in later groups. Each group can include parallel edges combined
by contraction. -/
inductive Layered (K : ℕ) (t : ℝ) : Weights n → Prop
  | nil : Layered K t 0
  | cons {A B : Weights n} {ω : ℝ} (ha : Graph A) (hw : Granular A ω)
      (hω : 0<ω) (hs : total A<2^K*ω) (hm : total B≤t^2*ω)
      (tail : Layered K t B) : Layered K t (A+B)

theorem Layered.graph (h : Layered K t G) : Graph G := by
  induction h with
  | nil => exact empty_graph
  | cons ha _ _ _ _ _ ih => exact join_graph ha ih

theorem Layered.folded (h : Layered K t G) (p : Fin n → Fin n) :
    Layered K t (squash p G) := by
  induction h with
  | nil => rw [squash_zero]; exact .nil
  | cons ha hw hω hs hm tail ih =>
    rw [squash_join]
    exact .cons (squash_graph ha p) (squash_grain ha hw p) hω
      ((squash_total ha p).trans_lt hs) ((squash_total tail.graph p).trans hm) ih

theorem Layered.first (h : Layered K t G) (hn : G≠0) :
    ∃ A B : Weights n,∃ ω : ℝ,G=A+B ∧ A≠0 ∧ Graph A ∧ Granular A ω ∧
      0<ω ∧ total A<2^K*ω ∧ total B≤t^2*ω ∧ Layered K t B := by
  induction h with
  | nil => exact (hn rfl).elim
  | @cons A B ω ha hw hω hs hm tail ih =>
    by_cases he : A=0
    · rw [he,zero_add] at hn ⊢
      exact ih hn
    exact ⟨A,B,ω,rfl,he,ha,hw,hω,hs,hm,tail⟩

noncomputable def accumulation (eps t : ℝ) (m : ℕ) := eps+64*t*m
noncomputable def unitBudget (eps : ℝ) (K : ℕ) : ℝ :=
    5*389^2*8^4*K^5/eps^2

theorem budget_nn (eps : ℝ) (K : ℕ) : 0≤unitBudget eps K := by
  unfold unitBudget; positivity

theorem smaller_tolerance (hk : 0<K) {eps : ℝ} (he : 0<eps) :
    tolerance (cutRate K) eps≤eps := by
  obtain ⟨h1,h2,_⟩ := rate_good hk
  have h3 := mul_le_mul_of_nonneg_left (show (cutRate K)^2≤1 by nlinarith) he.le
  unfold tolerance
  linarith only [h3,he]

#print axioms Layered.graph
#print axioms Layered.folded
#print axioms Layered.first
#print axioms budget_nn
#print axioms smaller_tolerance
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n K m : ℕ} {G A B F H J : Weights n} {eps t u : ℝ}
    {X : Finset (Fin n)} {p : Fin n → Fin n}

theorem induction_count (ha : Graph A) (hb : Graph B) (hc : Collapse A X p)
    (hu : 0≤u) (hf : ((edgesOf F).card:ℝ)≤u*(live A).card)
    (hh : ((edgesOf H).card:ℝ)≤2*u*(live (squash p B)).card)
    (hj : (edgesOf J).card≤(edgesOf H).card) :
    ((edgesOf (F+J)).card:ℝ)≤2*u*(live (A+B)).card := by
  have h1 := Nat.cast_le (α := ℝ) |>.mpr (hc.budget ha hb)
  push_cast at h1
  have h2 := Nat.cast_le (α := ℝ) |>.mpr (joint_count F J)
  rw [Nat.cast_add] at h2
  linarith only [mul_le_mul_of_nonneg_left h1 hu,h2,hf,hh,Nat.cast_le (α := ℝ) |>.mpr hj]

theorem Layered.sparse (h : Layered K t G) (hk : 0<K) (ht : 0<t) (hu : t≤1/16)
    (he : 0<eps) (he' : accumulation eps t m≤1) (hm : (live G).card≤m) :
    ∃ H,Sparsifier G H (accumulation eps t m) (accumulation eps t m) ∧
      ((edgesOf H).card:ℝ) ≤ 2*unitBudget eps K*(live G).card := by
  induction m generalizing G with
  | zero =>
    have hz : G=0 := by
      by_contra hh
      exact (live_pos hh).not_ge hm
    subst G
    refine ⟨0,empty_sparse _ _ _,?_⟩
    have hb := budget_nn eps K
    simp only [edgesOf,Matrix.zero_apply,ne_eq,not_true_eq_false,and_false,filter_false,
      card_empty,Nat.cast_zero]
    positivity
  | succ m ih =>
    by_cases hz : G=0
    · subst G
      refine ⟨0,empty_sparse _ _ _,?_⟩
      have hb := budget_nn eps K
      simp only [edgesOf,Matrix.zero_apply,ne_eq,not_true_eq_false,and_false,filter_false,
        card_empty,Nat.cast_zero]
      positivity
    obtain ⟨A,B,ω,h0,hn,ha,hw,hω,hs,hb,tail⟩ := h.first hz
    subst G
    obtain ⟨X,p,hc⟩ := find_collapse ha
    have hB := tail.graph
    have hl : (live (squash p B)).card≤m := by
      have := hc.budget ha hB
      have := live_pos hn
      omega
    have hnxt : accumulation eps t (m+1)=accumulation eps t m+64*t := by
      unfold accumulation
      push_cast
      ring
    rw [hnxt] at he' ⊢
    have hbase : eps≤accumulation eps t m := le_add_of_nonneg_right (by positivity)
    have hr : accumulation eps t m≤1 := by linarith only [he',ht]
    obtain ⟨H,hH,hcnt⟩ := ih (tail.folded p) hr hl
    obtain ⟨J,hj,hj',hjc,hjl⟩ := lift_graph hB hH.graph hH.contained
    obtain ⟨F,hf,hbudget⟩ := bounded_weights ha hw he (hbase.trans hr) hk hs
    have hF := relax_sparse ha hf ((smaller_tolerance hk he).trans hbase) hbase
    refine ⟨F+J,lift_sparse ha hB hj hj' hc hw hω ht hu (he.le.trans hbase) hr hb hjl hF hH,
      induction_count ha hB hc (budget_nn eps K) ?_ hcnt hjc⟩
    unfold unitBudget
    rw [div_mul_eq_mul_div]
    exact hbudget

#print axioms induction_count
#print axioms Layered.sparse
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {ω M : ℝ}

def Capped (G : Weights n) (M : ℝ) : Prop := ∀ i j,G i j≤M

noncomputable def heavy (G : Weights n) (ω : ℝ) : Weights n :=
    Matrix.of fun i j => if ω≤G i j then G i j else 0
noncomputable def light (G : Weights n) (ω : ℝ) : Weights n :=
    Matrix.of fun i j => if G i j<ω then G i j else 0

theorem threshold_sum (G : Weights n) (ω : ℝ) : heavy G ω+light G ω=G := by
  ext i j
  rcases le_or_gt ω (G i j) with h|h
  · simp [heavy,light,h,not_lt.mpr h]
  · simp [heavy,light,h,not_le.mpr h]

theorem heavy_graph (hg : Graph G) (ω : ℝ) : Graph (heavy G ω) := by
  refine ⟨?_,?_,?_⟩
  · ext i j; simp [heavy,symm_at hg.symm j i]
  · intro i j
    simp only [heavy,of_apply]
    split
    · exact hg.nn _ _
    exact le_rfl
  · intro i; simp [heavy,hg.loop]

theorem light_graph (hg : Graph G) (ω : ℝ) : Graph (light G ω) := by
  refine ⟨?_,?_,?_⟩
  · ext i j; simp [light,symm_at hg.symm j i]
  · intro i j
    simp only [light,of_apply]
    split
    · exact hg.nn _ _
    exact le_rfl
  · intro i; simp [light,hg.loop]

theorem heavy_grain (G : Weights n) (ω : ℝ) : Granular (heavy G ω) ω := by
  intro i j
  simp only [heavy,of_apply]
  split
  · exact fun _ => by assumption
  exact fun h => (h rfl).elim

theorem heavy_cap (hg : Graph G) (h : Capped G M) (ω : ℝ) : Capped (heavy G ω) M := by
  intro i j
  simp only [heavy,of_apply]
  split
  · exact h i j
  exact (hg.nn i j).trans (h i j)

theorem light_cap (G : Weights n) (hω : 0<ω) : Capped (light G ω) ω := by
  intro i j
  simp only [light,of_apply]
  split
  · exact le_of_lt (by assumption)
  exact hω.le

theorem cap_total (h : Capped G M) : total G≤(n:ℝ)^2*M := by
  calc
    _ ≤ ∑ _i : Fin n,∑ _j : Fin n,M := sum_le_sum fun i _ => sum_le_sum fun j _ => h i j
    _ = _ := by simp [pow_two,mul_assoc]

theorem heaviest (hg : Graph G) (h0 : G≠0) :
    ∃ i j,0<G i j ∧ Capped G (G i j) := by
  obtain ⟨i,j,h⟩ : ∃ i j,G i j≠0 := by
    by_contra! he
    exact h0 (by ext i j;exact he i j)
  obtain ⟨⟨a,b⟩,_,hm⟩ := exists_max_image univ (along G) ⟨(i,j),mem_univ _⟩
  exact ⟨a,b,(lt_of_le_of_ne (hg.nn i j) (Ne.symm h)).trans_le (hm (i,j) (mem_univ _)),
    fun i j => hm (i,j) (mem_univ _)⟩

#print axioms threshold_sum
#print axioms heavy_graph
#print axioms light_graph
#print axioms heavy_grain
#print axioms heavy_cap
#print axioms light_cap
#print axioms cap_total
#print axioms heaviest
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n k : ℕ} {G : Weights n} {ω M t : ℝ}

theorem light_decrease {i j : Fin n} (h : 0<G i j) (hω : ω≤G i j) :
    (used (along (light G ω))).card<(used (along G)).card := by
  have hs : used (along (light G ω)) ⊆ used (along G) := by
    intro e he
    have hh := (mem_filter.mp he).2
    refine mem_filter.mpr ⟨mem_univ _,fun hz => hh ?_⟩
    unfold along at hz
    simp [along,light,hz]
  apply card_lt_card
  refine (ssubset_iff_of_subset hs).mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,h.ne'⟩,?_⟩
  intro he
  exact (mem_filter.mp he).2 (by simp [along,light,not_lt.mpr hω])

theorem separated_scale (hk : (n:ℝ)^2<2^k) (hm : 0<M) :
    (n:ℝ)^2*M<2^(k+k)*(M/2^k) := by
  rw [pow_add,mul_assoc,mul_div_cancel₀ _ (by positivity : (2:ℝ)^k≠0)]
  exact mul_lt_mul_of_pos_right hk hm

theorem alternate (hg : Graph G) (hcap : Capped G M) (hm : 0≤M)
    (hk : (n:ℝ)^2<2^k) (ht : (n:ℝ)^2≤t^2*2^k) :
    ∃ A B,G=A+B ∧ Layered (k+k) t A ∧ Layered (k+k) t B ∧ total B≤(n:ℝ)^2*(M/2^k) := by
  induction w : (used (along G)).card using Nat.strong_induction_on generalizing M G with
  | _ w ih =>
    by_cases h0 : G=0
    · exact ⟨0,0,by simp [h0],.nil,.nil,by rw [total_zero]; positivity⟩
    obtain ⟨i,j,h1,h2⟩ := heaviest hg h0
    let ω := G i j/2^k
    have hp : 0<ω := by unfold ω; positivity
    have hu : ω≤G i j := div_le_self h1.le (one_le_pow₀ (by norm_num))
    have hx := light_decrease h1 hu
    rw [w] at hx
    obtain ⟨A,B,h3,h4,h5,h6⟩ := ih _ hx (light_graph hg ω) (light_cap G hp) hp.le rfl
    have hy : total (heavy G ω)<2^(k+k)*ω :=
      (cap_total (heavy_cap hg h2 ω)).trans_lt (separated_scale hk h1)
    have hz : total B≤t^2*ω := by
      refine h6.trans ?_
      rw [←mul_div_assoc,div_le_iff₀ (by positivity : 0<(2:ℝ)^k)]
      linarith only [mul_le_mul_of_nonneg_right ht hp.le]
    refine ⟨heavy G ω+B,A,?_,.cons (heavy_graph hg ω) (heavy_grain _ _) hp hy hz h5,h4,?_⟩
    · have he := threshold_sum G ω
      rw [h3] at he
      exact he.symm.trans (by abel)
    · have hh := cap_total (light_cap G hp)
      rw [h3,total_join] at hh
      apply le_trans (b := (n:ℝ)^2*ω)
      · linarith only [hh,total_nn h5.graph]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right (hcap i j) (by positivity))
        (sq_nonneg _)

#print axioms light_decrease
#print axioms separated_scale
#print axioms alternate
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n m : ℕ} {G : Weights n} {eps : ℝ}

def bandWidth (m : ℕ) := 14+6*m
def bandSteps (m : ℕ) := bandWidth m+bandWidth m
noncomputable def drift (n : ℕ) : ℝ := 1/(128*(n:ℝ)^2)

theorem band_pos (m : ℕ) : 0<bandSteps m := by unfold bandSteps bandWidth; omega

theorem drift_range (hn : 0<n) : 0<drift n ∧ drift n≤1/16 := by
  have h1 : (1:ℝ)≤n := by exact_mod_cast hn
  unfold drift
  refine ⟨by positivity,?_⟩
  rw [div_le_div_iff₀ (by positivity) (by norm_num)]
  nlinarith only [h1,sq_nonneg ((n:ℝ)-1)]

theorem enough_separation (hn : 0<n) (hm : n≤2^m) :
    (n:ℝ)^2<2^(bandWidth m) ∧ (n:ℝ)^2≤(drift n)^2*2^(bandWidth m) := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hu : (n:ℝ)≤2^m := by exact_mod_cast hm
  have hh := pow_le_pow_left₀ hp.le hu 6
  have h2 : (n:ℝ)^2≤(drift n)^2*2^(bandWidth m) := by
    rw [bandWidth,pow_add,mul_comm 6 m,pow_mul,drift]
    field_simp
    linarith only [hh]
  refine ⟨h2.trans_lt ?_,h2⟩
  have hh' : (drift n)^2<1 := by
    obtain ⟨h1,h3⟩ := drift_range hn
    nlinarith
  simpa only [one_mul] using mul_lt_mul_of_pos_right hh' (by positivity : 0<(2:ℝ)^(bandWidth m))

theorem final_error (hn : 0<n) (he : 1≤n*eps) :
    accumulation (eps/2) (drift n) n≤eps := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  unfold accumulation drift
  field_simp
  linarith only [he]

theorem colored (hg : Graph G) (hn : 0<n) (hm : n≤2^m) :
    ∃ A B,G=A+B ∧ Layered (bandSteps m) (drift n) A ∧ Layered (bandSteps m) (drift n) B := by
  obtain ⟨hk,ht⟩ := enough_separation hn hm
  obtain ⟨A,B,h1,h2,h3,_⟩ := alternate hg (total_dominates hg) (total_nn hg) hk ht
  exact ⟨A,B,h1,h2,h3⟩

#print axioms band_pos
#print axioms drift_range
#print axioms enough_separation
#print axioms final_error
#print axioms colored
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n m : ℕ} {G : Weights n} {eps : ℝ}

theorem one_color (h : Layered (bandSteps m) (drift n) G) (hn : 0<n)
    (he : 0<eps) (hu : eps≤1) (hb : 1≤n*eps) :
    ∃ H,Sparsifier G H eps eps ∧
      ((edgesOf H).card:ℝ)≤2*unitBudget (eps/2) (bandSteps m)*n := by
  have h0 := final_error hn hb
  obtain ⟨ht,ht'⟩ := drift_range hn
  have hm : (live G).card≤n := by simpa using card_le_univ (live G)
  obtain ⟨H,hh,hc⟩ := h.sparse (band_pos m) ht ht' (half_pos he) (h0.trans hu) hm
  exact ⟨H,relax_sparse h.graph hh h0 h0,hc.trans
    (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hm)
      (mul_nonneg (by norm_num) (budget_nn _ _)))⟩

theorem both_colors (hg : Graph G) (hn : 0<n) (hm : n≤2^m)
    (he : 0<eps) (hu : eps≤1) (hb : 1≤n*eps) :
    ∃ H,Sparsifier G H eps eps ∧
      ((edgesOf H).card:ℝ)≤4*unitBudget (eps/2) (bandSteps m)*n := by
  obtain ⟨A,B,hg',ha,hb'⟩ := colored hg hn hm
  obtain ⟨F,hf,hc⟩ := one_color ha hn he hu hb
  obtain ⟨J,hj,hd⟩ := one_color hb' hn he hu hb
  rw [hg']
  refine ⟨F+J,joint_sparse ha.graph hb'.graph hf hj,?_⟩
  have ht := Nat.cast_le (α := ℝ) |>.mpr (joint_count F J)
  rw [Nat.cast_add] at ht
  linarith only [ht,hc,hd]

theorem keep_input (hg : Graph G) (he : 0≤eps) : Sparsifier G G eps eps := by
  refine ⟨hg,fun _ _ => id,?_,?_⟩
  · intro v
    rw [sub_self,abs_zero]
    exact mul_nonneg he (charge_nn hg (scalar_test v))
  · intro w
    apply (compares_quantum w).mp
    rw [Compares,sub_self,abs_zero]
    exact mul_nonneg he (charge_nn hg (exchange_test w))

theorem trivial_count (G : Weights n) : ((edgesOf G).card:ℝ)≤(n:ℝ)^2 := by
  have h : (edgesOf G).card≤n^2 := by
    simpa [Ordered,pow_two] using card_le_univ (edgesOf G)
  exact_mod_cast h

theorem all_weights (hg : Graph G) (hn : 0<n) (hm : n≤2^m) (he : 0<eps) (hu : eps≤1) :
    ∃ H,Sparsifier G H eps eps ∧
      ((edgesOf H).card:ℝ)≤80*389^2*8^4*(bandSteps m:ℝ)^5*n/eps^2 := by
  rcases le_total 1 (n*eps) with hb|hb
  · obtain ⟨H,hh,hc⟩ := both_colors hg hn hm he hu hb
    refine ⟨H,hh,hc.trans_eq ?_⟩
    unfold unitBudget
    field_simp
    ring
  refine ⟨G,keep_input hg he.le,(trivial_count G).trans ?_⟩
  rw [le_div_iff₀ (by positivity : 0<eps^2),←mul_pow]
  have hn' : (1:ℝ)≤n := by exact_mod_cast hn
  have hl : (1:ℝ)≤(bandSteps m:ℝ)^5 :=
    one_le_pow₀ (by exact_mod_cast band_pos m)
  have hc := one_le_mul_of_one_le_of_one_le hl hn'
  have hy := pow_le_pow_left₀ (by positivity) hb 2
  linarith only [hy,hc]

#print axioms one_color
#print axioms both_colors
#print axioms keep_input
#print axioms trivial_count
#print axioms all_weights
end SparseTransfer

namespace SparseTransfer
open Finset

open Matrix QubitExchange
variable {n : ℕ} {G : Weights n} {eps : ℝ}

/-- For arbitrary nonnegative symmetric loopless real edge weights on n sites,
one weighted subgraph preserves all scalar energies and all complex qubit
exchange energies. The support bound is independent of the weight ratio. -/
theorem qubit_sparsifier (hg : Graph G) (he : 0<eps) (hu : eps≤1) :
    ∃ H : Weights n,Graph H ∧ (∀ i j,G i j=0 → H i j=0) ∧
      ((edgesOf H).card:ℝ)≤80*389^2*8^4*(28+12*(Nat.clog 2 n:ℝ))^5*n/eps^2 ∧
      (∀ x : Fin n → ℝ,|scalar H x-scalar G x|≤eps*scalar G x) ∧
      ∀ w : Wave n,|energy (quantum H) w-energy (quantum G) w|≤eps*energy (quantum G) w := by
  by_cases hn : n=0
  · subst n
    have h := keep_input hg he.le
    refine ⟨G,h.graph,h.contained,?_,h.classicalError,h.quantumError⟩
    simpa using trivial_count G
  obtain ⟨H,h,hc⟩ := all_weights hg (Nat.pos_of_ne_zero hn)
    (Nat.le_pow_clog (by decide : 1<2) n) he hu
  have hb : (bandSteps (Nat.clog 2 n):ℝ)=28+12*(Nat.clog 2 n:ℝ) := by
    unfold bandSteps bandWidth
    push_cast
    ring
  rw [hb] at hc
  exact ⟨H,h.graph,h.contained,hc,h.classicalError,h.quantumError⟩

#print axioms qubit_sparsifier
end SparseTransfer

