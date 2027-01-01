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

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

structure Walk (M : Weights n) : Prop where
  symm : Mᵀ=M
  positive : ∀ i j,0≤M i j
  sum : ∀ i,∑ j,M i j=1

theorem Walk.square {M : Weights n} (h : Walk M) : Walk (M*M) := by
  constructor
  · rw [transpose_mul,h.symm]
  · intro i j
    rw [Matrix.mul_apply]
    exact sum_nonneg fun k _ => mul_nonneg (h.positive i k) (h.positive k j)
  · intro i
    simp only [Matrix.mul_apply]
    rw [sum_comm]
    simp only [←mul_sum,h.sum,mul_one]

theorem Walk.psd {M : Weights n} (h : Walk M) : (M*M).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr h.square.symm,fun v => ?_⟩
  rw [star_trivial,←mulVec_mulVec,symmetry_dot _ h.symm]
  exact dot_pos _

theorem Walk.cost {M : Weights n} (h : Walk M) (f : State n) :
    0≤weighted M f := by
  exact sum_nonneg fun i _ => sum_nonneg fun j _ =>
    mul_nonneg (h.positive i j) (cost_nonneg i j f)

theorem Walk.energy {M : Weights n} (h : Walk M) (w : Wave n) :
    0≤energy (X M) w := by
  rw [x_energy]
  exact mul_nonneg (by positivity) (add_nonneg (h.cost _) (h.cost _))

theorem step_double {M : Weights n} (h : Walk M) (w : Wave n) :
    energy (X (M*M)) w≤2*energy (X M) w := by
  rw [x_energy,x_energy,mul_left_comm (2:ℝ),mul_add (2:ℝ)]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  exact add_le_add (two_step _ h.symm h.positive h.sum) (two_step _ h.symm h.positive h.sum)

theorem square_centered (hn : 1≤n) {M : Weights n} (h : Walk M) :
    (M-uniform n)*(M-uniform n)=M*M-uniform n := by
  rw [sub_mul,mul_sub,mul_sub,constant_right h.sum,constant_left h.symm h.sum,
    one_smul,uniform_sq hn,sub_self,sub_zero]

theorem square_size (hn : 1≤n) {M : Weights n} (h : Walk M) {r : ℝ}
    (hd : sizeBound (M-uniform n) r) :
    sizeBound (M*M-uniform n) (r^2) := by
  intro v
  rw [←square_centered hn h,←mulVec_mulVec,pow_two (r^2),mul_assoc]
  exact (hd _).trans (mul_le_mul_of_nonneg_left (hd v) (sq_nonneg _))

noncomputable def doubling (M : Weights n) : ℕ → Weights n
  | 0 => M
  | k+1 => doubling M k * doubling M k

theorem powers (M : Weights n) (k : ℕ) : doubling M k=M^(2^k) := by
  induction k with
  | zero => simp [doubling]
  | succ k ih => rw [doubling,ih,pow_succ (2:ℕ),pow_mul,pow_two]

theorem Walk.doubled {M : Weights n} (h : Walk M) (k : ℕ) : Walk (doubling M k) := by
  induction k with
  | zero => exact h
  | succ k ih => exact ih.square

#print axioms Walk.square
#print axioms Walk.psd
#print axioms Walk.cost
#print axioms Walk.energy
#print axioms step_double
#print axioms square_centered
#print axioms square_size
#print axioms powers
#print axioms Walk.doubled
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem dyadic_size (hn : 1≤n) {M : Weights n} (h : Walk M) {r : ℝ}
    (hd : sizeBound (M-uniform n) r) (k : ℕ) :
    sizeBound (doubling M k-uniform n) (r^(2^k)) := by
  induction k with
  | zero => simpa [doubling] using hd
  | succ k ih =>
    rw [doubling,pow_succ (2:ℕ),pow_mul]
    exact square_size hn (h.doubled k) ih

theorem dyadic_cost {M : Weights n} (h : Walk M) (w : Wave n) (k : ℕ) :
    energy (X (doubling M k)) w≤(2:ℝ)^k*energy (X M) w := by
  induction k with
  | zero => simp [doubling]
  | succ k ih =>
    rw [doubling,pow_succ',mul_assoc]
    exact (step_double (h.doubled k) w).trans (mul_le_mul_of_nonneg_left ih (by norm_num))

theorem dyadic_compare (hn : 1≤n) {M : Weights n} (h : Walk M) {r : ℝ}
    (hd : sizeBound (M-uniform n) r) (w : Wave n) (k : ℕ) (hk : 1≤k) :
    (1-2*r^(2^k))*energy (X (uniform n)) w ≤ (2:ℝ)^k*energy (X M) w := by
  have he : (doubling M k).PosSemidef := by
    cases k with
    | zero => omega
    | succ j => exact (h.doubled j).psd
  have hp : 0≤r^(2^k) := by
    cases k with
    | zero => omega
    | succ j =>
      rw [pow_succ (2:ℕ),pow_mul]
      exact sq_nonneg _
  have hw := h.doubled k
  have hb := (improved_psd hn hw.symm hw.sum hp (dyadic_size hn h hd k) he w).1
  rw [energy_sub] at hb
  linarith only [hb,dyadic_cost h w k]

noncomputable def addIdle (M : Weights n) : Weights n := (1/2:ℝ) • (M+1)

theorem idle_cost (M : Weights n) (f : State n) :
    weighted (addIdle M) f=weighted M f/2 := by
  have e : weighted (M+1) f=weighted M f+weighted 1 f := by
    simp only [weighted,Matrix.add_apply,add_mul,sum_add_distrib]
  rw [addIdle,weighted_smul,e,weighted_one]
  ring

theorem idle_half (M : Weights n) (w : Wave n) : energy (X M) w=2*energy (X (addIdle M)) w := by
  rw [x_energy,x_energy,idle_cost,idle_cost]
  ring

noncomputable def walkPrice : ℝ := 17592186044416/397167923263

theorem price_below : walkPrice < 443/10 := by
  norm_num [walkPrice]

theorem sixteen (hn : 1≤n) {M : Weights n} (h : Walk M) {r : ℝ}
    (hd : sizeBound (M-uniform n) r) (hr : r^2=25/32) (w : Wave n) :
    energy (X (uniform n)) w ≤ walkPrice*energy (X (addIdle M)) w := by
  have he := dyadic_compare hn h hd w 4 (by decide)
  have ep : r^(2^4)=((25:ℝ)/32)^8 := by
    rw [←hr,←pow_mul]
    rfl
  rw [ep,idle_half M w] at he
  norm_num [walkPrice] at he ⊢
  linarith only [he]

#print axioms dyadic_size
#print axioms dyadic_cost
#print axioms dyadic_compare
#print axioms idle_cost
#print axioms idle_half
#print axioms price_below
#print axioms sixteen
end QubitExchange


/- Reuse my local shear proof through AbsoluteGap. -/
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


namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ} {α : Type} [Fintype α]

noncomputable def labeled (e : Fin n ≃ α) (M : Matrix α α ℝ) : Weights n :=
    Matrix.of fun i j => M (e i) (e j)

omit [Fintype α] in
theorem labeled_symm (e : Fin n ≃ α) (M : Matrix α α ℝ) (hs : Mᵀ=M) :
    (labeled e M)ᵀ=labeled e M := by
  ext i j
  exact congrFun (congrFun hs (e i)) (e j)

theorem labeled_rows (e : Fin n ≃ α) (M : Matrix α α ℝ) (i : Fin n) :
    ∑ j,labeled e M i j=∑ y,M (e i) y :=
  Equiv.sum_comp e (M (e i))

theorem labeled_action (e : Fin n ≃ α) (M : Matrix α α ℝ) (v : Fin n → ℝ) :
    (labeled e M *ᵥ v) ∘ e.symm=M *ᵥ (v ∘ e.symm) := by
  funext x
  change (∑ i,M (e (e.symm x)) (e i)*v i)=∑ y,M x y*v (e.symm y)
  rw [←Equiv.sum_comp e (fun y => M x y*v (e.symm y))]
  simp

theorem labeled_sq (e : Fin n ≃ α) (v : Fin n → ℝ) : sq (v ∘ e.symm)=sq v := by
  rw [dot_sq,dot_sq]
  exact Equiv.sum_comp e.symm (fun i => (v i)^2)

theorem labeled_estimate (e : Fin n ≃ α) (M : Matrix α α ℝ) (q : ℝ)
    (he : ∀ v : α → ℝ,(∑ x,v x)=0 → sq (M *ᵥ v)≤q*sq v)
    (v : Fin n → ℝ) (hv : ∑ i,v i=0) : sq (labeled e M *ᵥ v)≤q*sq v := by
  have hz : ∑ x,(v ∘ e.symm) x=0 := (Equiv.sum_comp e.symm v).trans hv
  have h := he _ hz
  rwa [←labeled_action,labeled_sq,labeled_sq] at h

theorem proj_sum (hn : 1≤n) (v : Fin n → ℝ) : ∑ i,(centerOp n *ᵥ v) i=0 := by
  have h : ∑ i,(centerOp n *ᵥ v) i=(1:Fin n → ℝ) ⬝ᵥ (centerOp n *ᵥ v) :=
    by simp [dotProduct]
  rw [h]
  rw [symmetry_dot _ (center_symm n),center_one hn,zero_dotProduct]

theorem size_from_center (hn : 1≤n) {M : Weights n} (h : Walk M) {r : ℝ}
    (he : ∀ v : Fin n → ℝ,(∑ i,v i)=0 → sq (M *ᵥ v)≤r^2*sq v) :
    sizeBound (M-uniform n) r := by
  intro v
  have e : M*centerOp n=M-uniform n := by
    rw [centerOp,mul_sub,Matrix.mul_one,constant_right h.sum,one_smul]
  rw [←e,←mulVec_mulVec]
  exact (he _ (proj_sum hn v)).trans (mul_le_mul_of_nonneg_left (center_contractive hn v)
    (sq_nonneg _))

#print axioms labeled_symm
#print axioms labeled_rows
#print axioms labeled_action
#print axioms labeled_sq
#print axioms labeled_estimate
#print axioms proj_sum
#print axioms size_from_center
end QubitExchange

namespace QubitExchange
open Finset

open Matrix ShearExpansion
variable {n s : ℕ} [NeZero s]

theorem fast_walk (e : Fin n ≃ Grid s) : Walk (labeled e (fast s)) := by
  refine ⟨labeled_symm e _ (fast_adj s),?_,?_⟩
  · intro i j
    simp only [labeled,fast,transition,of_apply,twoWays,ShearExpansion.entry]
    positivity
  intro i
  rw [labeled_rows]
  have h := row_formula (affineFour 2) 0 8 (fun _ => 1) (e i)
  simp only [mulVec,dotProduct,mul_one] at h
  rw [fast,h]
  norm_num

theorem square_card (e : Fin n ≃ Grid s) : n=s^2 := by
  have he := Fintype.card_congr e
  simpa [Grid,ZMod.card,pow_two] using he

theorem size_fast (hn : 1≤n) (e : Fin n ≃ Grid s) :
    sizeBound (labeled e (fast s)-uniform n) fastRate := by
  apply size_from_center hn (fast_walk e)
  rw [fast_square]
  exact labeled_estimate e _ _ fast_contraction

theorem grid_lazy (e : Fin n ≃ Grid s) :
    labeled e (recorded s)=addIdle (labeled e (fast s)) := by
  rw [list_matches]
  ext i j
  simp only [labeled,affineWalk,fast,transition,of_apply,addIdle,Matrix.smul_apply,
    Matrix.add_apply,Matrix.one_apply,smul_eq_mul,ShearExpansion.entry,e.injective.eq_iff]
  ring

theorem comparison_270 (e : Fin n ≃ Grid s) (w : Wave n) :
    energy (X (uniform n)) w ≤ walkPrice*energy (X (labeled e (recorded s))) w := by
  have hn : 1≤n := by rw [square_card e]; exact pow_pos (NeZero.pos s) _
  rw [grid_lazy]
  exact sixteen hn (fast_walk e) (size_fast hn e) fast_square w

noncomputable def numbering (s : ℕ) [NeZero s] : Fin (s^2) ≃ Grid s :=
  (Fintype.equivFinOfCardEq (by simp [Grid,ZMod.card,pow_two] : Fintype.card (Grid s)=s^2)).symm

theorem square_comparison (s : ℕ) [NeZero s] (w : Wave (s^2)) :
    energy (X (uniform (s^2))) w ≤
    walkPrice*energy (X (labeled (numbering s) (recorded s))) w :=
  comparison_270 _ w

#print axioms fast_walk
#print axioms square_card
#print axioms size_fast
#print axioms grid_lazy
#print axioms comparison_270
#print axioms square_comparison
end QubitExchange

namespace QubitExchange
open Finset

open Matrix ShearExpansion
variable {n s : ℕ} [NeZero s]

def edgePerm (e : Fin n ≃ Grid s) (p : Grid s ≃ Grid s) : SitePerm n :=
  (e.trans p).trans e.symm

noncomputable def edges (e : Fin n ≃ Grid s) (f : State n) :=
  ∑ a : Fin 4,∑ i,cost i (edgePerm e (affineFour 2 a) i) f

omit [NeZero s] in
theorem select_edge (e : Fin n ≃ Grid s) (p : Grid s ≃ Grid s) (f : State n) (i : Fin n) :
    (∑ j,ShearExpansion.entry (p (e i)) (e j)*cost i j f)=cost i (edgePerm e p i) f := by
  simp only [ShearExpansion.entry,←e.symm_apply_eq,ite_mul,one_mul,zero_mul]
  exact Fintype.sum_ite_eq _ (fun j => cost i j f)

omit [NeZero s] in
theorem reverse_edges (e : Fin n ≃ Grid s) (p : Grid s ≃ Grid s) (f : State n) :
    (∑ i,cost i (edgePerm e p.symm i) f)=∑ i,cost i (edgePerm e p i) f := by
  rw [←Equiv.sum_comp (edgePerm e p) (fun i => cost i (edgePerm e p.symm i) f)]
  apply sum_congr rfl
  intro i _
  have he : edgePerm e p.symm (edgePerm e p i)=i := (edgePerm e p).left_inv i
  rw [he,cost_reverse]

omit [NeZero s] in
theorem paired_edges (e : Fin n ≃ Grid s) (p : Grid s ≃ Grid s) (f : State n) :
    (∑ i,∑ j,twoWays p (e i) (e j)*cost i j f) =
      2*(∑ i,cost i (edgePerm e p i) f) := by
  simp only [twoWays,add_mul,sum_add_distrib,select_edge,reverse_edges e p,two_mul]

theorem forward_weight (e : Fin n ≃ Grid s) (f : State n) :
    4*weighted (labeled e (recorded s)) f=edges e f/2 := by
  rw [list_matches]
  have he : (∑ i,∑ j,(∑ a,twoWays (affineFour 2 a) (e i) (e j))*cost i j f)=
      2*edges e f := by
    simp only [sum_mul]
    have h (i : Fin n) : (∑ j,∑ a,twoWays (affineFour 2 a) (e i) (e j)*cost i j f)=
        ∑ a,∑ j,twoWays (affineFour 2 a) (e i) (e j)*cost i j f := sum_comm
    simp only [h]
    rw [sum_comm]
    simp only [paired_edges,edges,←mul_sum]
  have hd (i j : Fin n) :
      8*ShearExpansion.entry (e i) (e j)*cost i j f=0 := by
    by_cases h : i=j
    · subst j; simp [cost_self]
    simp [ShearExpansion.entry,e.injective.ne h]
  simp only [weighted,labeled,affineWalk,transition,of_apply,div_mul_eq_mul_div,
    add_mul,hd,add_zero,←sum_div,he]
  ring

#print axioms select_edge
#print axioms reverse_edges
#print axioms paired_edges
#print axioms forward_weight
end QubitExchange

namespace QubitExchange
open Finset

open Matrix ShearExpansion
variable {n s : ℕ} [NeZero s]

noncomputable def forwards (e : Fin n ≃ Grid s) : Operator n :=
  (1/2:ℝ) • ∑ a : Fin 4,∑ i,bond i (edgePerm e (affineFour 2 a) i)

noncomputable def Y (e : Fin n ≃ Grid s) : Matrix (Bits n) (Bits n) ℂ :=
  (1/2:ℂ) • ∑ a : Fin 4,∑ i,(1-exchange i (edgePerm e (affineFour 2 a) i))

omit [NeZero s] in
theorem y_as_real (e : Fin n ≃ Grid s) : Y e=cx (forwards e) := by
  simp [forwards,cx_smul,cx_sum,cx_bond,Y]

theorem forward_form (e : Fin n ≃ Grid s) (f : State n) :
    f ⬝ᵥ forwards e *ᵥ f=4*weighted (labeled e (recorded s)) f := by
  rw [forward_weight]
  simp only [forwards,smul_mulVec,sum_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_sum,
    bond_form,edges]
  ring

theorem forward_energy (e : Fin n ≃ Grid s) (w : Wave n) :
    (n:ℝ)*energy (X (labeled e (recorded s))) w=energy (Y e) w/4 := by
  have hp : (0:ℝ)<n := by exact_mod_cast (show 1≤n by
    rw [square_card e];exact pow_pos (NeZero.pos s) _)
  rw [y_as_real,cx_energy,forward_form,forward_form,x_energy]
  field_simp

theorem y_nonneg (e : Fin n ≃ Grid s) (w : Wave n) : 0≤energy (Y e) w := by
  rw [y_as_real,cx_energy,forward_form,forward_form,forward_weight,forward_weight]
  have he (f : State n) : 0≤edges e f :=
    sum_nonneg fun _ _ => sum_nonneg fun _ _ => cost_nonneg _ _ _
  exact add_nonneg (div_nonneg (he _) (by norm_num)) (div_nonneg (he _) (by norm_num))

/-- Equation (6) on C50 page 270, with a smaller uniform price.
Loops vanish and all repeated directed labels are counted. -/
theorem forward_comparison (e : Fin n ≃ Grid s) (w : Wave n) :
    (n:ℝ)*energy (X (uniform n)) w ≤ (walkPrice/4)*energy (Y e) w := by
  apply le_trans (mul_le_mul_of_nonneg_left (comparison_270 e w) (Nat.cast_nonneg _))
  rw [mul_left_comm,forward_energy]
  exact le_of_eq (by ring)

theorem price_round (e : Fin n ≃ Grid s) (w : Wave n) :
    (n:ℝ)*energy (X (uniform n)) w ≤ (443/40)*energy (Y e) w := by
  exact (forward_comparison e w).trans (mul_le_mul_of_nonneg_right
    (by linarith only [price_below]) (y_nonneg e w))

#print axioms y_as_real
#print axioms forward_form
#print axioms forward_energy
#print axioms y_nonneg
#print axioms forward_comparison
#print axioms price_round
end QubitExchange

namespace QubitExchange
open Finset

variable {H K : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem simultaneous_swaps (U V : H →ₗᵢ[ℂ] H)
    (hu : ∀ x,U (U x)=x) (hc : ∀ x,U (V x)=V (U x)) (x : H) :
    ‖x-U (V x)‖^2 ≤ ‖x-U x‖^2+‖x-V x‖^2 := by
  let u := x-U (V x)
  let v := U x-V x
  have he : ‖v‖=‖u‖ := by
    have e : U u=v := by simp [u,v,hu]
    rw [←e,U.norm_map]
  have ha : ‖u+v‖≤2*‖x-V x‖ := by
    have e : u+v=(x-V x)+U (x-V x) := by
      rw [map_sub]
      unfold u v
      abel
    rw [e,two_mul]
    simpa only [U.norm_map] using norm_add_le (x-V x) (U (x-V x))
  have hb : ‖u-v‖≤2*‖x-U x‖ := by
    have e : u-v=(x-U x)+V (x-U x) := by
      rw [map_sub,←hc]
      unfold u v
      abel
    rw [e,two_mul]
    simpa only [V.norm_map] using norm_add_le (x-U x) (V (x-U x))
  have hp := parallelogram_law_with_norm ℂ u v
  rw [he] at hp
  change ‖u‖^2≤_
  linarith only [hp,pow_le_pow_left₀ (norm_nonneg _) ha 2,pow_le_pow_left₀ (norm_nonneg _) hb 2]

theorem contraction_change (R : H →ₗ[ℂ] K) (hr : ∀ x,‖R x‖≤‖x‖)
    (x y : H) (b : ℝ) (hb : 0<b) :
    ‖R y‖^2≤(1+b)*‖R x‖^2+(1+1/b)*‖x-y‖^2 := by
  have h : ‖R y‖ ≤ ‖R x‖+‖x-y‖ := by
    apply (norm_le_insert' (R y) (R x)).trans
    rw [norm_sub_rev,←map_sub]
    exact add_le_add le_rfl (hr _)
  apply (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
  field_simp
  linarith only [sq_nonneg (b*‖R x‖-‖x-y‖)]

theorem representative (R : H →ₗ[ℂ] K) (hr : ∀ x,‖R x‖≤‖x‖)
    (U V : H →ₗᵢ[ℂ] H) (hu : ∀ x,U (U x)=x) (hc : ∀ x,U (V x)=V (U x))
    (x : H) (b : ℝ) (hb : 0<b) :
    ‖R (U (V x))‖^2≤(1+b)*‖R x‖^2+(1+1/b)*(‖x-U x‖^2+‖x-V x‖^2) :=
  (contraction_change R hr _ _ b hb).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_left (simultaneous_swaps U V hu hc x)
      (by positivity)))

#print axioms simultaneous_swaps
#print axioms contraction_change
#print axioms representative
end QubitExchange

namespace QubitExchange
open Finset

open ShearExpansion
variable {s : ℕ} [NeZero s]

theorem two_residues (s a : ℕ) (h : a<2*s) : s ∣ a ↔ a=0 ∨ a=s := by
  constructor
  · rintro ⟨k,rfl⟩
    by_cases hk : k<2
    · interval_cases k <;> simp
    · have hh := Nat.mul_le_mul_left s (le_of_not_gt hk)
      rw [mul_comm s 2] at hh
      omega
  · rintro (rfl|rfl) <;> simp

noncomputable def fixedLines (x : ZMod s) : ℕ :=
  (if 2*x=0 then 1 else 0)+(if 2*x+1=0 then 1 else 0)

theorem fixed_equation (x : ZMod s) (b : ℕ) (hb : b≤1) :
    2*x+b=0 ↔ 2*x.val+b=0 ∨ 2*x.val+b=s := by
  have h : ((2*x.val+b : ℕ) : ZMod s)=2*x+b := by
    simp
  have hx := x.val_lt
  rw [←h,ZMod.natCast_eq_zero_iff,two_residues s _ (by omega)]

theorem fixed_pair (x : ZMod s) :
    fixedLines x=(if x=0 then 1 else 0)+(if x=↑(s/2) then 1 else 0) := by
  have hs := NeZero.pos s
  have ez : x=0 ↔ x.val=0 := by
    rw [←(ZMod.val_injective s).eq_iff]
    simp
  have em : x=↑(s/2) ↔ x.val=s/2 := by
    rw [←(ZMod.val_injective s).eq_iff,ZMod.val_natCast_of_lt (by omega)]
  have e0 := fixed_equation x 0 (by decide)
  have e1 := fixed_equation x 1 (by decide)
  simp only [Nat.cast_zero,add_zero] at e0
  simp only [Nat.cast_one] at e1
  simp only [fixedLines,ez,em,e0,e1]
  split_ifs <;> first | omega | grind

theorem fixed_sum (s : ℕ) [NeZero s] : (∑ x : ZMod s,fixedLines x)=2 := by
  simp [fixed_pair,sum_add_distrib]

noncomputable def idleCount (s : ℕ) [NeZero s] :=
   ∑ x : Grid s,∑ a : Fin 4,if affineFour 2 a x=x then 1 else 0

omit [NeZero s] in
theorem grid_fixed (x y : ZMod s) :
    (∑ a : Fin 4,if affineFour 2 a (x,y)=(x,y) then 1 else 0)=fixedLines y+fixedLines x := by
  rw [Fin.sum_univ_four]
  simp [affineFour,horizontal,vertical,east,north,add_assoc,fixedLines]

theorem idle_total (s : ℕ) [NeZero s] : idleCount s=4*s := by
  rw [idleCount,Fintype.sum_prod_type]
  simp only [grid_fixed,sum_add_distrib,fixed_sum,sum_const,card_univ,ZMod.card,
    smul_eq_mul,←mul_sum]
  ring

#print axioms two_residues
#print axioms fixed_equation
#print axioms fixed_pair
#print axioms fixed_sum
#print axioms grid_fixed
#print axioms idle_total
end QubitExchange

namespace QubitExchange
open Finset

open ShearExpansion

noncomputable def liveCount (s : ℕ) [NeZero s] :=
  ∑ x : Grid s,∑ a : Fin 4,if affineFour 2 a x=x then 0 else 1

theorem count_total (s : ℕ) [NeZero s] : liveCount s+idleCount s=4*s^2 := by
  have he (x : Grid s) (a : Fin 4) :
      (if affineFour 2 a x=x then 0 else 1)+(if affineFour 2 a x=x then 1 else 0)=1 := by
    split <;> rfl
  simp only [liveCount,idleCount,←sum_add_distrib,he,sum_const,card_univ,
    Fintype.card_fin,smul_eq_mul,Grid,Fintype.card_prod,ZMod.card]
  ring

theorem live_total (q : ℕ) : liveCount (q+1)=4*(q+1)*q := by
  have h := count_total (q+1)
  rw [idle_total] at h
  nlinarith only [h]

def side (d : ℕ) := (d-1).sqrt+1

theorem area (d : ℕ) (hd : 1≤d) : d≤(side d)^2 ∧ (side d)^2≤2*d := by
  have h := Nat.sqrt_le (d-1)
  have h' := Nat.lt_succ_sqrt (d-1)
  have e : d-1+1=d := Nat.sub_add_cancel hd
  unfold side
  constructor
  · rw [pow_two]
    have hstep : d≤(d-1).sqrt.succ*(d-1).sqrt.succ := by omega
    exact hstep
  · nlinarith only [h,e,sq_nonneg (((d-1).sqrt:ℤ)-1)]

theorem count_generic (q d : ℕ) (hq : q*q<d) : 5*(4*(q+1)*q)≤24*d := by
  rcases (show q≤2 ∨ 3≤q by omega) with h|h
  · interval_cases q <;> omega
  · nlinarith only [show q*q+1≤d by omega,Nat.mul_le_mul_left (q-2) h,Nat.sub_add_cancel (show 2≤q by omega),h]

theorem count_24 (q d : ℕ) (hq : q*q<d) (hd : 24 ∣ d) :
    33*(4*(q+1)*q)≤136*d := by
  rcases le_or_gt 33 q with h|h
  · have he := Nat.mul_le_mul_right q h
    nlinarith only [he,hq]
  · obtain ⟨m,rfl⟩ := hd
    interval_cases q <;> omega

theorem counted (d : ℕ) (hd : 1≤d) :
    5*liveCount ((d-1).sqrt+1)≤24*d ∧
      (24∣d → 33*liveCount ((d-1).sqrt+1)≤136*d) := by
  rw [live_total]
  have he : (d-1).sqrt*(d-1).sqrt<d := lt_of_le_of_lt (Nat.sqrt_le _) (by omega)
  exact ⟨count_generic _ _ he,count_24 _ _ he⟩

#print axioms count_total
#print axioms live_total
#print axioms area
#print axioms count_generic
#print axioms count_24
#print axioms counted
end QubitExchange

namespace QubitExchange
open Finset

variable {ι : Type} [Fintype ι]

noncomputable def comparisons (d : ℕ) := liveCount ((d-1).sqrt+1)
noncomputable def printed (N : ℕ) (d : ι → ℕ) := N+∑ v,comparisons (d v)

theorem overhead (N : ℕ) (d : ι → ℕ) (hd : ∀ v,1≤d v) (ht : (∑ v,d v)≤2*N) :
    5*printed N d≤53*N := by
  have h : 5*(∑ v,comparisons (d v))≤24*(∑ v,d v) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun v _ => (counted (d v) (hd v)).1
  unfold printed
  omega

theorem overhead24 (N : ℕ) (d : ι → ℕ) (hd : ∀ v,1≤d v) (ht : (∑ v,d v)≤2*N)
    (hm : ∀ v,24∣d v) : 33*printed N d≤305*N := by
  have h : 33*(∑ v,comparisons (d v))≤136*(∑ v,d v) := by
    rw [mul_sum,mul_sum]
    exact sum_le_sum fun v _ => (counted (d v) (hd v)).2 (hm v)
  unfold printed
  omega

theorem split_multiple (a b c : ℕ) : 24∣(24*a+48*b+48*c) := by
  exact ⟨a+2*b+2*c,by ring⟩

theorem comparison_slack (old reassigned shift check : ℝ)
    (h : old≤(1+443/20)*reassigned+(1+1/(443/20))*shift)
    (he : shift≤443/20*check) : old≤463/20*(reassigned+check) := by
  linarith only [h,he]

theorem normalized107 {a b : ℕ} {L G R Y : ℝ}
    (ha : 0<a) (hb : 0<b) (hf : 33*b≤305*a)
    (hg : 0≤G) (lower : 2*G*a≤L) (hc : L≤463/20*(R+Y)) :
    G/107≤(R+Y)/b := by
  have hp : (0:ℝ)<b := by exact_mod_cast hb
  have e : (33:ℝ)*b≤305*a := by exact_mod_cast hf
  have ea : (0:ℝ)<a := by exact_mod_cast ha
  rw [le_div_iff₀ hp]
  linarith only [lower,hc,mul_le_mul_of_nonneg_left e hg,mul_nonneg hg ea.le]

#print axioms overhead
#print axioms overhead24
#print axioms split_multiple
#print axioms comparison_slack
#print axioms normalized107
end QubitExchange

namespace QubitExchange
open Finset

open ShearExpansion
variable {n s : ℕ} [NeZero s]

noncomputable def changeCost (w : Wave n) (i j : Fin n) :=
  ∑ x,‖w x-w (x ∘ Equiv.swap i j)‖^2

theorem change_real (w : Wave n) (i j : Fin n) :
    changeCost w i j=2*cost i j (realPart w)+2*cost i j (imagPart w) := by
  rw [cost_twice,cost_twice]
  simp only [changeCost,Complex.sq_norm,Complex.normSq_apply,Complex.sub_re,Complex.sub_im,
    sum_add_distrib,diff,realPart,imagPart]
  simp only [pow_two]

theorem uniform_price (hn : 1≤n) (w : Wave n) :
    (∑ i,∑ j,changeCost w i j)/n = 2*n*energy (X (uniform n)) w := by
  have h : (0:ℝ)<n := by exact_mod_cast hn
  rw [x_energy,uniform_form,uniform_form]
  simp only [change_real,sum_add_distrib,←mul_sum,allCost]
  field_simp

theorem representative_cost (e : Fin n ≃ Grid s) (w : Wave n) (I : Finset (Fin n)) :
    (∑ i ∈ I,∑ j,changeCost w i j)/n ≤ 443/20*energy (Y e) w := by
  have hn : 1≤n := by rw [square_card e]; exact pow_pos (NeZero.pos s) _
  have hi : (∑ i ∈ I,∑ j,changeCost w i j) ≤ ∑ i,∑ j,changeCost w i j := by
    apply sum_le_sum_of_subset_of_nonneg (subset_univ I)
    intro i _ _
    exact sum_nonneg fun j _ => sum_nonneg fun x _ => sq_nonneg _
  apply le_trans (div_le_div_of_nonneg_right hi (Nat.cast_nonneg _))
  rw [uniform_price hn]
  linarith only [price_round e w]

theorem representative_tensor {α : Type} [Fintype α] (e : Fin n ≃ Grid s)
    (w : α → Wave n) (I : Finset (Fin n)) :
    (∑ i ∈ I,∑ j,∑ a,changeCost (w a) i j)/n ≤
     443/20*(∑ a,energy (Y e) (w a)) := by
  have h (i : Fin n) : (∑ j,∑ a,changeCost (w a) i j)=∑ a,∑ j,changeCost (w a) i j :=
    sum_comm
  simp only [h]
  rw [sum_comm,sum_div,mul_sum]
  exact sum_le_sum fun a _ => representative_cost e (w a) I

#print axioms change_real
#print axioms uniform_price
#print axioms representative_cost
#print axioms representative_tensor
end QubitExchange

namespace QubitExchange
open Finset

open ShearExpansion
variable {Ω : Type} [Fintype Ω] {n s : ℕ} [NeZero s]

noncomputable def avg (p g : Ω → ℝ) : ℝ := ∑ w,p w*g w

def uniformAt (p : Ω → ℝ) (r : Ω → Fin n) : Prop :=
  ∀ j, (∑ w,if r w=j then p w else 0)=1/n

theorem uniform_sum (p : Ω → ℝ) (r : Ω → Fin n) (h : uniformAt p r)
    (g : Fin n → ℝ) : avg p (fun w => g (r w))=(∑ j,g j)/n := by
  unfold uniformAt at h
  calc
    _ = ∑ w,∑ j,(if r w=j then p w else 0)*g j := by
      simp [avg,ite_mul]
    _ = _ := by
      rw [sum_comm]
      simp only [←sum_mul,h,←mul_sum]
      ring

theorem avg_sum {ι : Type} [Fintype ι] (p : Ω → ℝ) (g : ι → Ω → ℝ) :
    avg p (fun w => ∑ i,g i w)=∑ i,avg p (g i) := by
  simp only [avg,mul_sum]
  exact sum_comm

theorem avg_linear (p g h : Ω → ℝ) (a b : ℝ) :
    avg p (fun w => a*g w+b*h w)=a*avg p g+b*avg p h := by
  simp only [avg,mul_add,sum_add_distrib,mul_sum]
  congr 1 <;> apply sum_congr rfl <;> intro w _ <;> ring

theorem avg_mono {p g h : Ω → ℝ} (hp : ∀ w,0≤p w) (he : ∀ w,g w≤h w) :
    avg p g≤avg p h := sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (he w) (hp w)

theorem avg_const {p : Ω → ℝ} (hp : ∑ w,p w=1) (c : ℝ) : avg p (fun _ => c)=c := by
  rw [avg,←sum_mul,hp,one_mul]

theorem common_site {α : Type} [Fintype α] (e : Fin n ≃ Grid s)
    (v : α → Wave n) (I : Finset (Fin n)) (p : Ω → ℝ) (r : Ω → Fin n)
    (h : uniformAt p r) :
    avg p (fun w => ∑ i ∈ I,∑ a,changeCost (v a) i (r w))≤
      443/20*(∑ a,energy (Y e) (v a)) := by
  rw [uniform_sum p r h (fun j => ∑ i ∈ I,∑ a,changeCost (v a) i j),sum_comm]
  exact representative_tensor e v I

#print axioms uniform_sum
#print axioms avg_sum
#print axioms avg_linear
#print axioms avg_mono
#print axioms avg_const
#print axioms common_site
end QubitExchange

namespace QubitExchange
open Finset

open ShearExpansion
variable {Ω ι : Type} [Fintype Ω] [Fintype ι]

structure SplitBlock (Ω : Type) where
  n : ℕ
  q : ℕ
  labels : Fin n ≃ Grid (q+1)
  spectator : ℕ
  vector : Fin spectator → Wave n
  used : Finset (Fin n)
  pick : Ω → Fin n

noncomputable def SplitBlock.shift (B : SplitBlock Ω) (w : Ω) :=
  ∑ i ∈ B.used,∑ a,changeCost (B.vector a) i (B.pick w)

noncomputable def SplitBlock.price (B : SplitBlock Ω) :=
  ∑ a,energy (Y B.labels) (B.vector a)

theorem multi_site (p : Ω → ℝ) (B : ι → SplitBlock Ω)
    (h : ∀ i,uniformAt p (B i).pick) :
    avg p (fun w => ∑ i,(B i).shift w) ≤ 443/20*(∑ i,(B i).price) := by
  rw [avg_sum p (fun i w => (B i).shift w),mul_sum]
  exact sum_le_sum fun i _ => common_site (B i).labels (B i).vector (B i).used p (B i).pick (h i)

variable {ε H K : Type} [Fintype ε] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]

theorem split_form (p : Ω → ℝ) (hp : ∀ w,0≤p w) (hn : ∑ w,p w=1)
    (B : ι → SplitBlock Ω) (hm : ∀ i,uniformAt p (B i).pick)
    (R : ε → H →ₗ[ℂ] K) (hr : ∀ e x,‖R e x‖≤‖x‖)
    (U V : Ω → ε → H →ₗᵢ[ℂ] H)
    (hu : ∀ w e x,U w e (U w e x)=x) (hc : ∀ w e x,U w e (V w e x)=V w e (U w e x))
    (x : H)
    (assign : ∀ w,(∑ e,(‖x-U w e x‖^2+‖x-V w e x‖^2))≤∑ i,(B i).shift w) :
    avg p (fun w => ∑ e,‖R e (U w e (V w e x))‖^2) ≤
    463/20*((∑ e,‖R e x‖^2)+∑ i,(B i).price) := by
  let S := ∑ e,‖R e x‖^2
  let D (w : Ω) := ∑ i,(B i).shift w
  apply comparison_slack _ _ _ _ _ (multi_site p B hm)
  have hstep (w : Ω) : (∑ e,‖R e (U w e (V w e x))‖^2) ≤
      (1+443/20)*S+(1+1/(443/20))*D w := by
    apply le_trans _ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (assign w) (by norm_num)))
    rw [show S=∑ e,‖R e x‖^2 from rfl,mul_sum,mul_sum,←sum_add_distrib]
    exact sum_le_sum fun e _ =>
      representative (R e) (hr e) (U w e) (V w e) (hu w e) (hc w e) x _ (by norm_num)
  have he := avg_mono hp (g:=fun w => ∑ e,‖R e (U w e (V w e x))‖^2)
    (h:=fun w => (1+443/20)*S+(1+1/(443/20))*D w) hstep
  rwa [avg_linear p (fun _ => S) D,avg_const hn] at he

#print axioms multi_site
#print axioms split_form
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

structure Pairing (p : SitePerm n) : Prop where
  reverse : ∀ i,p (p i)=i
  distinct : ∀ i,p i≠i

def pairs (m : ℕ) : SitePerm (m+m) :=
  (finSumFinEquiv.symm.trans (Equiv.sumComm (Fin m) (Fin m))).trans finSumFinEquiv

theorem paired (m : ℕ) : Pairing (pairs m) := by
  let e : Fin m ⊕ Fin m ≃ Fin (m+m) := finSumFinEquiv
  let p := Equiv.sumComm (Fin m) (Fin m)
  constructor
  · intro i
    change e (p (e.symm (e (p (e.symm i)))))=i
    rw [e.symm_apply_apply]
    have he : ∀ x,p (p x)=x := by intro x; cases x <;> rfl
    rw [he,e.apply_symm_apply]
  · intro i h
    change e (p (e.symm i))=i at h
    have he := congrArg e.symm h
    rw [e.symm_apply_apply] at he
    have hn : ∀ x,p x≠x := by
      intro x
      cases x <;> simp [p]
    exact hn _ he

noncomputable def pairFactor (p : SitePerm n) (x : Bits n) (i : Fin n) :=
  if i<p i then occ x (p i)-occ x i else 1

noncomputable def singlets (p : SitePerm n) : State n := fun x => ∏ i,pairFactor p x i

theorem singlets_nonzero {p : SitePerm n} (h : Pairing p) : singlets p≠0 := by
  let x : Bits n := fun i => if i<p i then 0 else 1
  have hx (i : Fin n) : pairFactor p x i=1 := by
    by_cases e : i<p i
    · simp [pairFactor,e,occ,x,h.reverse,not_lt_of_ge e.le]
    simp [pairFactor,e]
  intro hz
  have hh := congrFun hz x
  simp [singlets,hx] at hh

theorem pair_flip {p : SitePerm n} (h : Pairing p) (i : Fin n) (hi : i<p i)
    (x : Bits n) (k : Fin n) :
    pairFactor p (x ∘ Equiv.swap i (p i)) k =
      (if k=i then -1 else 1)*pairFactor p x k := by
  by_cases hk : k=i
  · subst k
    simp [pairFactor,hi,occ]
  by_cases hp : k=p i
  · subst k
    simp [pairFactor,h.reverse,not_lt_of_ge hi.le,h.distinct]
  have h1 : p k≠i := by
    intro he
    apply hp
    rw [←he,h.reverse]
  have h2 : p k≠p i := p.injective.ne hk
  simp [pairFactor,occ,Equiv.swap_apply_of_ne_of_ne hk hp,
    Equiv.swap_apply_of_ne_of_ne h1 h2,hk]

theorem paired_sign {p : SitePerm n} (h : Pairing p) (i : Fin n) (hi : i<p i)
    (x : Bits n) : singlets p (x ∘ Equiv.swap i (p i))= -singlets p x := by
  simp only [singlets,pair_flip h i hi,prod_mul_distrib]
  simp

theorem singlets_sign {p : SitePerm n} (h : Pairing p) (i : Fin n)
    (x : Bits n) : singlets p (x ∘ Equiv.swap i (p i))= -singlets p x := by
  rcases lt_or_gt_of_ne (h.distinct i) with e|e
  · have hh := paired_sign h (p i) (by rw [h.reverse];exact e) x
    rwa [h.reverse,Equiv.swap_comm (p i) i] at hh
  · exact paired_sign h i e x

#print axioms paired
#print axioms singlets_nonzero
#print axioms pair_flip
#print axioms paired_sign
#print axioms singlets_sign
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n t : ℕ}

theorem upper_low {f : State n} (h : Lowest t f) :
    2*allCost f ≤ (n:ℝ)*(n+2)*sq f := by
  rw [complete_low h,←mul_assoc]
  have hm : (2:ℝ)*t≤n := by exact_mod_cast h.small
  apply mul_le_mul_of_nonneg_right _ (dot_pos f)
  linarith only [sq_nonneg ((n:ℝ)-2*t),hm]

theorem complete_upper (v : State n) :
    2*allCost v ≤ (n:ℝ)*(n+2)*sq v := by
  let A : Operator n := ((n:ℝ)*(n+2)) • (1:Operator n) - (2:ℝ) • totalOp n
  have ha : compatible A := ((one_compatible n).smul _).sub ((total_compatible n).smul _)
  have hs : Aᵀ=A := by simp only [A,transpose_sub,transpose_smul,transpose_one,total_symm]
  have e (f : State n) : f ⬝ᵥ A *ᵥ f=(n:ℝ)*(n+2)*sq f-2*allCost f := by
    simp only [A,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      total_form,sq]
  rw [←sub_nonneg,←e]
  exact lowest_form ha hs (fun _ _ h => by rw [e,sub_nonneg];exact upper_low h) v

noncomputable def matching (p : SitePerm n) : Weights n :=
  Matrix.of fun i j => if p i=j then 1 else 0

theorem matching_walk {p : SitePerm n} (h : Pairing p) : Walk (matching p) := by
  constructor
  · ext i j
    have e : p j=i ↔ p i=j := by
      constructor
      · rintro rfl;exact h.reverse j
      · rintro rfl;exact h.reverse i
    simp only [matching,transpose_apply,of_apply,e]
  · intro i j; simp [matching]; split <;> norm_num
  · intro i; simp [matching]

theorem matching_size (hn : 1≤n) {p : SitePerm n} (h : Pairing p) :
    sizeBound (matching p-uniform n) 1 := by
  apply size_from_center hn (matching_walk h)
  intro v _
  have hv : matching p *ᵥ v=v ∘ p := by funext i; simp [matching,mulVec,dotProduct]
  rw [hv,dot_sq,dot_sq,one_pow,one_mul]
  exact le_of_eq (Equiv.sum_comp p fun i => (v i)^2)

theorem matching_weight {p : SitePerm n} (h : Pairing p) :
    weighted (matching p) (singlets p)=2*n*sq (singlets p) := by
  have he (i : Fin n) : cost i (p i) (singlets p)=2*sq (singlets p) := by
    rw [cost,dot_sq,mul_sum]
    apply sum_congr rfl
    intro x _
    rw [diff,singlets_sign h]
    ring
  simp [weighted,matching,ite_mul,he]
  ring

theorem matching_complete {p : SitePerm n} (h : Pairing p) :
    2*allCost (singlets p)=(n:ℝ)*(n+2)*sq (singlets p) := by
  apply le_antisymm (complete_upper _)
  have hW := matching_walk h
  have hs : Bistochastic (matching p) :=
    ⟨hW.positive,hW.sum,fun j => by simp_rw [symm_at hW.symm _ j]; exact hW.sum j⟩
  have he := stochastic_scale hs (singlets p)
  rw [matching_weight h] at he
  linarith only [he]

#print axioms upper_low
#print axioms complete_upper
#print axioms matching_walk
#print axioms matching_size
#print axioms matching_weight
#print axioms matching_complete
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem real_energy (M : Weights n) (f : State n) :
    energy (X M) (asWave f)=1/(n:ℝ)*weighted M f := by
  have he : realPart (asWave f)=f := by funext x;simp [realPart,asWave]
  have ei : imagPart (asWave f)=0 := by funext x;simp [imagPart,asWave]
  rw [x_energy,he,ei,←weighted_form M (0 : State n),zero_dotProduct,add_zero]

theorem singlet_form (hn : 1≤n) {p : SitePerm n} (h : Pairing p) :
    weighted (uniform n) (singlets p)=((n:ℝ)+2)/2*sq (singlets p) := by
  rw [uniform_form]
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp
  linarith only [matching_complete h]

theorem singlet_positive (hn : 1≤n) {p : SitePerm n} (h : Pairing p) :
    0<energy (X (uniform n)) (asWave (singlets p)) := by
  have h0 : 0<sq (singlets p) :=
    lt_of_le_of_ne (dot_pos _) (Ne.symm (mt dotProduct_self_eq_zero.mp (singlets_nonzero h)))
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  rw [real_energy,singlet_form hn h]
  positivity

theorem matching_equality (hn : 1≤n) {p : SitePerm n} (h : Pairing p) :
    energy (X (matching p)-X (uniform n)) (asWave (singlets p)) =
      ratio n*energy (X (uniform n)) (asWave (singlets p)) := by
  rw [energy_sub,real_energy,real_energy,matching_weight h,singlet_form hn h,ratio]
  have hp : 0<(n:ℝ) := by exact_mod_cast hn
  field_simp
  ring

theorem matching_iso (p : SitePerm n) (v : Fin n → ℝ) :
    sq (matching p *ᵥ v)=sq v := by
  have hv : matching p *ᵥ v=v ∘ p := by funext i; simp [matching,mulVec,dotProduct]
  rw [hv,dot_sq,dot_sq]
  exact Equiv.sum_comp p (fun i => (v i)^2)

theorem even_maximum (m : ℕ) (hm : 1≤m) :
    let n := m+m
    ∃ (M : Weights n) (w : Wave n), Walk M ∧ sizeBound (M-uniform n) 1 ∧
      0<energy (X (uniform n)) w ∧
      energy (X M-X (uniform n)) w=ratio n*energy (X (uniform n)) w := by
  have hn : 1≤m+m := by omega
  exact ⟨matching (pairs m),asWave (singlets (pairs m)),matching_walk (paired m),
    matching_size hn (paired m),singlet_positive hn (paired m),matching_equality hn (paired m)⟩

#print axioms real_energy
#print axioms singlet_form
#print axioms singlet_positive
#print axioms matching_equality
#print axioms matching_iso
#print axioms even_maximum
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

noncomputable def mixture (p : SitePerm n) (a b : ℝ) : Weights n :=
  uniform n + (a • centerOp n + b • (matching p-uniform n))

theorem mixture_symm {p : SitePerm n} (h : Pairing p) (a b : ℝ) :
    (mixture p a b)ᵀ=mixture p a b := by
  simp only [mixture,transpose_add,transpose_smul,uniform_symm,center_symm,
    shifted_symm (matching_walk h).symm]

theorem mixture_entry (p : SitePerm n) (a b : ℝ) (i j : Fin n) :
    mixture p a b i j=(1-a-b)/n+(if i=j then a else 0)+(if p i=j then b else 0) := by
  simp only [mixture,centerOp,matching,uniform,flat,of_apply,Matrix.add_apply,
    Matrix.sub_apply,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul]
  split_ifs <;> ring

theorem mixture_walk (hn : 1≤n) {p : SitePerm n} (h : Pairing p) {a b : ℝ} (ha : 0≤a)
    (hc : a+b≤1) (hd : 0≤(1-a-b)/n+b) : Walk (mixture p a b) := by
  refine ⟨mixture_symm h a b,?_,?_⟩
  · intro i j
    have he : 0≤(1-a-b)/n :=
      div_nonneg (by linarith only [hc]) (by positivity)
    rw [mixture_entry]
    split_ifs <;> linarith only [ha,hd,he]
  · intro i
    have hg := shifted_rows hn (matching_walk h).sum i
    simp only [mixture,Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,sum_add_distrib,
      ←mul_sum,centered_row hn,uniform_row hn,hg,mul_zero,add_zero]

theorem mixture_act (p : SitePerm n) (a b : ℝ) (v : Fin n → ℝ) :
    (mixture p a b-uniform n) *ᵥ v =
      a • (centerOp n *ᵥ v) + b • ((matching p-uniform n) *ᵥ v) := by
  rw [mixture,add_sub_cancel_left,add_mulVec,smul_mulVec,smul_mulVec]

theorem sq_scaled_sum {α : Type} [Fintype α] (a b : ℝ) (v w : α → ℝ) :
    sq (a • v+b • w)=a^2*sq v+2*a*b*(v ⬝ᵥ w)+b^2*sq w := by
  simp only [sq,add_dotProduct,dotProduct_add,smul_dotProduct,dotProduct_smul,
    smul_eq_mul,dotProduct_comm w v]
  ring

theorem mixture_size (hn : 1≤n) {p : SitePerm n} (h : Pairing p) {a : ℝ} (ha : 0≤a)
    (b : ℝ) : sizeBound (mixture p a b-uniform n) (a+|b|) := by
  intro v
  let x := centerOp n *ᵥ v
  let y := (matching p-uniform n) *ᵥ v
  have hx : sq x≤sq v := center_contractive hn v
  have hy : sq y≤sq v := by
    simpa only [one_pow,one_mul] using matching_size hn h v
  have hxy : |x ⬝ᵥ y|≤sq v := by
    have h1 : 0≤sq (x+y) := dot_pos _
    have h2 : 0≤sq (x-y) := dot_pos _
    simp only [sq,add_dotProduct,sub_dotProduct,dotProduct_add,dotProduct_sub,
      dotProduct_comm y x] at hx hy h1 h2 ⊢
    rw [abs_le]
    constructor <;> linarith only [hx,hy,h1,h2]
  have hab : b*(x ⬝ᵥ y)≤ |b| *sq v := by
    apply le_trans (le_abs_self _)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hxy (abs_nonneg b)
  rw [mixture_act,sq_scaled_sum,add_sq,sq_abs]
  change a^2*sq x+2*a*b*(x ⬝ᵥ y)+b^2*sq y≤_
  linarith only [mul_le_mul_of_nonneg_left hx (sq_nonneg a),
    mul_le_mul_of_nonneg_left hy (sq_nonneg b),mul_le_mul_of_nonneg_left hab ha]

#print axioms mixture_symm
#print axioms mixture_entry
#print axioms mixture_walk
#print axioms mixture_act
#print axioms sq_scaled_sum
#print axioms mixture_size
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

theorem mixture_positive (hn : 1≤n) {p : SitePerm n} (h : Pairing p) {a b : ℝ}
    (hab : |b|≤a) : (mixture p a b).PosSemidef := by
  rw [posSemidef_iff_dotProduct_mulVec]
  refine ⟨isHermitian_iff_isSymm.mpr (mixture_symm h _ _),fun v => ?_⟩
  let x := centerOp n *ᵥ v
  have he : v ⬝ᵥ (matching p-uniform n) *ᵥ v=x ⬝ᵥ matching p *ᵥ x := by
    rw [←projected_shift hn (matching_walk h).symm (matching_walk h).sum,sandwich]
  have hs : sizeBound (matching p) 1 := by
    intro w;rw [matching_iso,one_pow,one_mul]
  have hb : |x ⬝ᵥ matching p *ᵥ x| ≤ sq x := by
    simpa only [one_mul] using size_to_form (by norm_num : (0:ℝ)≤1) hs x
  have hc : |b*(x ⬝ᵥ matching p *ᵥ x)|≤a*sq x := by
    rw [abs_mul]
    exact mul_le_mul hab hb (abs_nonneg _) ((abs_nonneg _).trans hab)
  rw [star_trivial,mixture,add_mulVec,add_mulVec,smul_mulVec,smul_mulVec,dotProduct_add,
    dotProduct_add,dotProduct_smul,dotProduct_smul,smul_eq_mul,smul_eq_mul,
    proj_form (uniform_symm _) (uniform_sq hn),proj_form (center_symm _) (center_sq hn),he]
  exact add_nonneg (dot_pos _) (by
    change 0≤a*sq x+b*(x ⬝ᵥ matching p *ᵥ x)
    linarith only [(abs_le.mp hc).1])

theorem weighted_add (M N : Weights n) (f : State n) :
    weighted (M+N) f=weighted M f+weighted N f := by
  simp only [weighted,Matrix.add_apply,add_mul,sum_add_distrib]

theorem mixture_equality (hn : 1≤n) {p : SitePerm n} (h : Pairing p) (a b : ℝ) :
    energy (X (mixture p a b)-X (uniform n)) (asWave (singlets p)) =
      (b*ratio n-a)*energy (X (uniform n)) (asWave (singlets p)) := by
  have he := matching_equality hn h
  rw [energy_sub,real_energy,real_energy] at he
  rw [x_sub_energy,real_energy,real_energy,mixture,add_sub_cancel_left,weighted_add,
    weighted_smul,weighted_smul,centerOp,weighted_sub,weighted_sub,weighted_one]
  linear_combination b*he

theorem lower_signed (hn : 1≤n) {p : SitePerm n} (h : Pairing p) (r : ℝ)
    (hr : 0≤r) (hrn : r≤1/n) :
    ∃ M : Weights n, Walk M ∧ sizeBound (M-uniform n) r ∧
    energy (X M-X (uniform n)) (asWave (singlets p))=
      -(ratio n*r)*energy (X (uniform n)) (asWave (singlets p)) := by
  refine ⟨mixture p 0 (-r),mixture_walk hn h le_rfl (by linarith) ?_,?_,?_⟩
  · have he := div_le_div_of_nonneg_right (show 1≤1-0- -r by linarith only [hr])
      (Nat.cast_nonneg (α:=ℝ) n)
    linarith only [hrn,he]
  · simpa only [abs_neg,abs_of_nonneg hr,zero_add] using mixture_size hn h le_rfl (-r)
  · rw [mixture_equality hn h]
    ring

#print axioms mixture_positive
#print axioms weighted_add
#print axioms mixture_equality
#print axioms lower_signed
end QubitExchange

namespace QubitExchange
open Finset

open Matrix
variable {n : ℕ}

/-- Equality within symmetric nonnegative stochastic matrices with the specified
centered norm budget. A Boolean selects the positive semidefinite subclass. -/
def realizes (w : Wave n) (r z : ℝ) (psd : Bool) : Prop :=
    ∃ M : Weights n, Walk M ∧ (psd=true → M.PosSemidef) ∧ sizeBound (M-uniform n) r ∧
      energy (X M-X (uniform n)) w=z*r*energy (X (uniform n)) w

theorem equality_cases (hn : 1≤n) {p : SitePerm n} (h : Pairing p) (r : ℝ)
    (hr : 0≤r) (hrn : r≤1/n) :
    let w := asWave (singlets p)
    realizes w r (ratio n) false ∧ realizes w r (-ratio n) false ∧
    realizes w r ((ratio n-1)/2) true ∧ realizes w r (-((ratio n+1)/2)) true := by
  have hp : (0:ℝ)<n := by exact_mod_cast hn
  have hr1 : r≤1 := hrn.trans (one_div_le_one_div_of_le (by norm_num)
    (by exact_mod_cast hn : (1:ℝ)≤n) |>.trans (by norm_num))
  have ha : 0≤r/2 := by positivity
  have e : r/2+r/2=r := by ring
  have hv : 0≤(1-r)/n := div_nonneg (sub_nonneg.mpr hr1) hp.le
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨mixture p 0 r,mixture_walk hn h le_rfl (by linarith) ?_,by simp,?_,?_⟩
    · linarith only [hv,hr]
    · simpa only [abs_of_nonneg hr,zero_add] using mixture_size hn h le_rfl r
    · rw [mixture_equality hn h];ring
  · obtain ⟨M,hM,hd,he⟩ := lower_signed hn h r hr hrn
    exact ⟨M,hM,by simp,hd,by rw [he];ring⟩
  · refine ⟨mixture p (r/2) (r/2),mixture_walk hn h ha (by linarith) ?_,
      fun _ => mixture_positive hn h (abs_of_nonneg ha).le,?_,?_⟩
    · rw [show 1-r/2-r/2=1-r by ring]
      exact add_nonneg hv ha
    · simpa only [abs_of_nonneg ha,e] using mixture_size hn h ha (r/2)
    · rw [mixture_equality hn h];ring
  · refine ⟨mixture p (r/2) (-(r/2)),mixture_walk hn h ha (by linarith) ?_,
      fun _ => mixture_positive hn h (by rw [abs_neg,abs_of_nonneg ha]),?_,?_⟩
    · rw [show 1-r/2- -(r/2)=1 by ring]
      linarith only [hrn,hr]
    · simpa only [abs_neg,abs_of_nonneg ha,e] using mixture_size hn h ha (-(r/2))
    · rw [mixture_equality hn h];ring

theorem optimal_even (m : ℕ) (hm : 1≤m) (r : ℝ) (hr : 0<r) (hrn : r≤1/(↑(m+m):ℝ)) :
    let n := m+m
    ∃ w : Wave n, 0<energy (X (uniform n)) w ∧
      realizes w r (ratio n) false ∧ realizes w r (-ratio n) false ∧
      realizes w r ((ratio n-1)/2) true ∧ realizes w r (-((ratio n+1)/2)) true := by
  have hn : 1≤m+m := by omega
  exact ⟨asWave (singlets (pairs m)),singlet_positive hn (paired m),
    equality_cases hn (paired m) r hr.le hrn⟩

#print axioms equality_cases
#print axioms optimal_even
end QubitExchange

