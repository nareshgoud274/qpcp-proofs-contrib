import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.RingTheory.Polynomial.Eisenstein.Criterion
import Mathlib.RingTheory.Polynomial.GaussLemma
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



namespace StageTest
open Finset

open Matrix

abbrev Word (N : ℕ) := Fin N → Bool
abbrev Op (α : Type) := Matrix α α ℝ
variable {N : ℕ}

def flip (j : ℕ) (x : Word N) : Word N :=
    fun i => if i.val≤j then !(x i) else x i

noncomputable def readBit (x : Word N) (i : ℕ) : ℝ :=
    if h : i<N then if x ⟨i,h⟩ then -1 else 1 else 1

noncomputable def parity (x : Word N) (j : ℕ) :=
    ∏ i∈range j,readBit x i

theorem flip_flip (j : ℕ) (x : Word N) : flip j (flip j x)=x := by
  funext i
  by_cases h : i.val≤j <;> simp [flip,h]

theorem flip_comm (j k : ℕ) (x : Word N) :
    flip j (flip k x)=flip k (flip j x) := by
  funext i
  by_cases h : i.val≤j <;> by_cases h' : i.val≤k <;> simp [flip,h,h']

theorem read_flip (x : Word N) (j i : ℕ) (hi : i<N) :
    readBit (flip j x) i=(if i≤j then (-1:ℝ) else 1)*readBit x i := by
  by_cases h : i≤j <;> cases e : x ⟨i,hi⟩ <;> simp [readBit,flip,h,hi,e]

theorem parity_step (x : Word N) (j : ℕ) :
    parity x (j+1)=parity x j*readBit x j := prod_range_succ _ _

theorem parity_sq (x : Word N) (j : ℕ) : parity x j*parity x j=1 := by
  induction j with
  | zero => simp [parity]
  | succ j ih =>
    rw [parity_step,mul_mul_mul_comm,ih,one_mul]
    unfold readBit
    split_ifs <;> norm_num

theorem parity_flip (x : Word N) (j k : ℕ) (hk : k≤N) :
    parity (flip j x) k=(-1:ℝ)^(min (j+1) k)*parity x k := by
  induction k with
  | zero => simp [parity]
  | succ k ih =>
    rw [parity_step,read_flip x _ _ hk,parity_step,ih (by omega)]
    by_cases h : k≤j
    · rw [ite_eq_left h,min_eq_right (by omega : k≤j+1),
        min_eq_right (by omega : k+1≤j+1),pow_succ]
      ring
    rw [ite_eq_right h,min_eq_left (by omega : j+1≤k),min_eq_left (by omega : j+1≤k+1)]
    ring

#print axioms flip_flip
#print axioms flip_comm
#print axioms read_flip
#print axioms parity_step
#print axioms parity_sq
#print axioms parity_flip
end StageTest

namespace StageTest
open Finset

open Matrix
variable {N : ℕ}

noncomputable def stringOp (N j : ℕ) : Op (Word N) :=
    Matrix.of fun x y => if flip j x=y then parity x j else 0

def toggle (j : ℕ) (x : Word N) : Word N :=
    fun i => if i.val=j then !(x i) else x i

noncomputable def probe (N j : ℕ) : Op (Word N) :=
    Matrix.of fun x y => if toggle (j+1) x=y then readBit x j else 0

theorem two_flips (x : Word N) (j : ℕ) :
    flip (j+1) (flip j x)=toggle (j+1) x := by
  funext i
  by_cases h : i.val≤j
  · simp [flip,toggle,h,show i.val≤j+1 by omega,show i.val≠j+1 by omega]
  by_cases e : i.val=j+1
  · simp [flip,toggle,e]
  simp [flip,toggle,h,e,show ¬i.val≤j+1 by omega]

theorem string_action (v : Word N → ℝ) (x : Word N) (j : ℕ) :
    (stringOp N j *ᵥ v) x=parity x j*v (flip j x) := by
  simp [stringOp,mulVec,dotProduct,ite_mul]

theorem probe_action (v : Word N → ℝ) (x : Word N) (j : ℕ) :
    (probe N j *ᵥ v) x=readBit x j*v (toggle (j+1) x) := by
  simp [probe,mulVec,dotProduct,ite_mul]

theorem string_square (j : ℕ) (hj : j<N) :
    stringOp N j*stringOp N j=((-1:ℝ)^j) • (1:Op (Word N)) := by
  apply Matrix.ext_of_mulVec_single
  intro y
  funext x
  rw [←mulVec_mulVec,smul_mulVec,one_mulVec]
  simp only [string_action,parity_flip x j j hj.le,min_eq_right (Nat.le_succ j),flip_flip,
    Pi.smul_apply,smul_eq_mul]
  linarith only [congrArg (fun a => (-1:ℝ)^j*((Pi.single y 1 : Word N → ℝ) x)*a) (parity_sq x j)]

theorem string_transpose (j : ℕ) (hj : j<N) :
    (stringOp N j)ᵀ=((-1:ℝ)^j) • stringOp N j := by
  ext x y
  by_cases h : flip j x=y
  · subst y
    simp [stringOp,flip_flip,parity_flip x j j hj.le]
  have hm : flip j y≠x := by
    intro he
    exact h (by rw [←he,flip_flip])
  simp [stringOp,h,hm]

theorem strings_anti (j k : ℕ) (h : j<k) (hk : k<N) :
    stringOp N j*stringOp N k = -(stringOp N k*stringOp N j) := by
  apply Matrix.ext_of_mulVec_single
  intro y
  funext x
  rw [neg_mulVec,←mulVec_mulVec,←mulVec_mulVec]
  simp only [string_action,parity_flip x j k hk.le,parity_flip x k j (h.trans hk).le,
    min_eq_left (show j+1≤k from h),min_eq_right (by omega : j≤k+1),flip_comm k j,Pi.neg_apply,pow_succ]
  ring

theorem consecutive (j : ℕ) (h : j+1<N) :
    stringOp N j*stringOp N (j+1)=((-1:ℝ)^(j+1)) • probe N j := by
  apply Matrix.ext_of_mulVec_single
  intro y
  funext x
  rw [smul_mulVec,←mulVec_mulVec]
  simp only [string_action,parity_flip x j (j+1) h.le,min_self,two_flips,parity_step,
    Pi.smul_apply,smul_eq_mul,probe_action]
  linarith only [congrArg
    (fun a => (-1:ℝ)^(j+1)*readBit x j*(Pi.single y 1 : Word N → ℝ) (toggle (j+1) x)*a) (parity_sq x j)]

#print axioms two_flips
#print axioms string_action
#print axioms probe_action
#print axioms string_square
#print axioms string_transpose
#print axioms strings_anti
#print axioms consecutive
end StageTest

namespace StageTest
open Finset

open Matrix
variable {n N : ℕ} {α ι κ : Type} [Fintype α] [DecidableEq α]

def skewly (M N : Op α) : Prop := M*N=-(N*M)

structure Axis (F : ι → Op α) (s : ℝ) : Prop where
  tr : ∀ i,(F i)ᵀ=s • F i
  sq : ∀ i,F i*F i=s • (1:Op α)
  anti : ∀ i j,i≠j → skewly (F i) (F j)

structure Frame (A : ι → Op α) (B : κ → Op α) : Prop where
  left : Axis A 1
  right : Axis B (-1)
  cross : ∀ i j,skewly (A i) (B j)

omit [DecidableEq α] in
theorem skewly.reverse {A B : Op α} (h : skewly A B) : skewly B A := by
  rw [skewly] at h ⊢
  rw [h,neg_neg]

theorem skewly.scale {A B : Op α} (h : skewly A B) (a b : ℝ) :
    skewly (a • A) (b • B) := by
  rw [skewly] at h ⊢
  simp only [smul_mul_assoc,mul_smul_comm,smul_smul,h,smul_neg,mul_comm b a]

theorem arbitrary_anti (j k : ℕ) (h : j≠k) (hj : j<N) (hk : k<N) :
    skewly (stringOp N j) (stringOp N k) := by
  rcases lt_or_gt_of_ne h with e|e
  · exact strings_anti _ _ e hk
  exact skewly.reverse (strings_anti _ _ e hj)

noncomputable def evenOp (i : Fin (n+1)) : Op (Word (2*n+1)) :=
    ((-1:ℝ)^i.val) • stringOp (2*n+1) (2*i.val)
noncomputable def oddOp (i : Fin n) : Op (Word (2*n+1)) :=
    (-((-1:ℝ)^i.val)) • stringOp (2*n+1) (2*i.val+1)

theorem sign_even (i : ℕ) : (-1:ℝ)^(2*i)=1 := by rw [pow_mul];simp

theorem sign_odd (i : ℕ) : (-1:ℝ)^(2*i+1) = -1 := by rw [pow_succ,sign_even,one_mul]

theorem sign_product (i : ℕ) : (-1:ℝ)^i*(-1)^i=1 := by
  rw [←pow_add,←two_mul,sign_even]

theorem chain_frame (n : ℕ) : Frame (@evenOp n) (@oddOp n) := by
  refine ⟨⟨?_,?_,?_⟩,⟨?_,?_,?_⟩,?_⟩
  · intro i
    rw [evenOp,transpose_smul,string_transpose _ (by omega : 2*i.val<2*n+1),sign_even,
      one_smul,one_smul]
  · intro i
    rw [evenOp,smul_mul_assoc,mul_smul_comm,string_square _ (by omega : 2*i.val<2*n+1),
      smul_smul,sign_product,sign_even,one_smul]
  · intro i j h
    apply skewly.scale
    exact arbitrary_anti _ _ (by intro e; exact h (Fin.ext (by omega))) (by omega) (by omega)
  · intro i
    rw [oddOp,transpose_smul,string_transpose _ (by omega : 2*i.val+1<2*n+1),sign_odd,
      smul_comm]
  · intro i
    rw [oddOp,smul_mul_assoc,mul_smul_comm,string_square _ (by omega : 2*i.val+1<2*n+1),
      smul_smul,neg_mul_neg,sign_product,sign_odd,one_smul]
  · intro i j h
    apply skewly.scale
    exact arbitrary_anti _ _ (by intro e; exact h (Fin.ext (by omega))) (by omega) (by omega)
  · intro i j
    apply skewly.scale
    exact arbitrary_anti _ _ (by omega) (by omega) (by omega)

#print axioms skewly.reverse
#print axioms skewly.scale
#print axioms arbitrary_anti
#print axioms sign_even
#print axioms sign_odd
#print axioms sign_product
#print axioms chain_frame
end StageTest

namespace StageTest
open Finset

open Matrix
variable {n : ℕ}

theorem first_product (j : Fin n) :
    evenOp j.castSucc*oddOp j=probe (2*n+1) (2*j.val) := by
  rw [evenOp,oddOp,Fin.val_castSucc,smul_mul_assoc,mul_smul_comm,
    consecutive _ (by omega : 2*j.val+1<2*n+1),sign_odd,smul_smul,mul_neg,
    sign_product,smul_smul,neg_mul_neg,one_mul,one_smul]

theorem second_product (j : Fin n) :
    evenOp j.succ*oddOp j= -probe (2*n+1) (2*j.val+1) := by
  have hr := (chain_frame n).cross j.succ j
  rw [skewly] at hr
  rw [hr,evenOp,oddOp,Fin.val_succ,smul_mul_assoc,mul_smul_comm,
    show 2*(j.val+1)=2*j.val+1+1 by omega,consecutive _ (by omega : 2*j.val+1+1<2*n+1),
    show 2*j.val+1+1=2*(j.val+1) by omega,sign_even,one_smul,smul_smul,pow_succ,
    mul_neg_one,neg_mul_neg,sign_product,one_smul]

noncomputable def pathSum (n : ℕ) : Op (Word (2*n+1)) :=
    ∑ j : Fin n,(probe (2*n+1) (2*j.val)+probe (2*n+1) (2*j.val+1))

theorem path_product (n : ℕ) :
    pathSum n=∑ j : Fin n,(evenOp j.castSucc-evenOp j.succ)*oddOp j := by
  simp only [sub_mul,first_product,second_product,sub_neg_eq_add,pathSum]
#print axioms first_product
#print axioms second_product
#print axioms path_product
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α ι κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
  {F : ι → Op α} {B : κ → Op α} {s : ℝ}

noncomputable def mix (F : ι → Op α) (v : ι → ℝ) := ∑ i,v i • F i

theorem Axis.trans (h : Axis F s) (v : ι → ℝ) :
    (mix F v)ᵀ=s • mix F v := by
  simp only [mix,transpose_sum,transpose_smul,h.tr,Finset.smul_sum]
  exact sum_congr rfl (fun i _ => smul_comm _ _ _)

omit [Fintype ι] in
theorem Axis.paired (h : Axis F s) (i j : ι) [DecidableEq ι] :
    F i*F j+F j*F i=if i=j then (2*s) • (1:Op α) else 0 := by
  by_cases e : i=j
  · subst j
    rw [ite_eq_left rfl,h.sq,two_mul,add_smul]
  have e' := h.anti i j e
  rw [skewly] at e'
  rw [ite_eq_right e,e',neg_add_cancel]

theorem Axis.mix_pair (h : Axis F s) (v w : ι → ℝ) :
    mix F v*mix F w+mix F w*mix F v=(2*s*(v ⬝ᵥ w)) • (1:Op α) := by
  classical
  simp only [mix,sum_mul,mul_sum]
  rw [sum_comm,←sum_add_distrib]
  rw [dotProduct,mul_sum,sum_smul]
  apply sum_congr rfl
  intro i _
  rw [←sum_add_distrib]
  have e (j : ι) :
      (v i • F i)*(w j • F j)+(w j • F j)*(v i • F i)
        =(v i*w j) • (F i*F j+F j*F i) := by
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,smul_add,mul_comm (w j)]
  simp only [e,h.paired,smul_ite,smul_zero,Finset.sum_ite_eq,mem_univ,ite_true,
    smul_smul,mul_comm (2*s)]

theorem Frame.mix_cross (h : Frame F B) (v : ι → ℝ) (w : κ → ℝ) :
    skewly (mix F v) (mix B w) := by
  simp only [skewly,mix,sum_mul,mul_sum]
  rw [sum_comm,←sum_neg_distrib]
  apply sum_congr rfl
  intro i _
  rw [←sum_neg_distrib]
  exact sum_congr rfl (fun j _ => (h.cross i j).scale _ _)
#print axioms Axis.trans
#print axioms Axis.paired
#print axioms Axis.mix_pair
#print axioms Frame.mix_cross
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α ι κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
  {F : ι → Op α} {B : κ → Op α} {s : ℝ}

theorem Axis.mix_square (h : Axis F s) (v : ι → ℝ) :
    mix F v*mix F v=(s*(v ⬝ᵥ v)) • (1:Op α) := by
  have hh := h.mix_pair v v
  rw [mul_assoc,two_mul,add_smul] at hh
  rw [←two_smul ℝ,←two_smul ℝ] at hh
  exact smul_right_injective (Op α) (show (2:ℝ)≠0 by norm_num) hh

theorem Axis.mix_anti (h : Axis F s) {v w : ι → ℝ} (hd : v ⬝ᵥ w=0) :
    skewly (mix F v) (mix F w) := by
  have hh := h.mix_pair v w
  rw [hd,mul_zero,zero_smul] at hh
  exact eq_neg_of_add_eq_zero_left hh

variable {U V W : Op α}
omit [DecidableEq α] in
theorem skewly.both (h : skewly U V) (k : skewly U W) :
    U*(V*W)=(V*W)*U := by
  rw [skewly] at h k
  rw [←mul_assoc,h,neg_mul,mul_assoc,k,mul_neg,neg_neg,mul_assoc]

omit [DecidableEq α] in
theorem skewly.sign (h : skewly U V) : skewly U (U*V) := by
  rw [skewly] at h ⊢
  rw [mul_assoc,←neg_mul,←neg_eq_iff_eq_neg.mpr h,neg_mul_neg]

omit [DecidableEq α] in
theorem skewly.squared (h : skewly U V) :
    (U*V)*(U*V) = -(U*U*(V*V)) := by
  rw [skewly] at h
  rw [mul_assoc,←mul_assoc V,show V*U= -(U*V) by rw [h,neg_neg],
    neg_mul,mul_neg,mul_assoc,mul_assoc]

noncomputable def part (F : ι → Op α) (B : κ → Op α) (v : ι → ℝ) (w : κ → ℝ) :=
    mix F v*mix B w

theorem Frame.part_symm (h : Frame F B) (v : ι → ℝ) (w : κ → ℝ) :
    (part F B v w)ᵀ=part F B v w := by
  rw [part,transpose_mul,h.left.trans,h.right.trans,one_smul,neg_one_smul,neg_mul]
  exact (h.mix_cross v w).symm

theorem Frame.part_sq (h : Frame F B) {v : ι → ℝ} (hv : v ⬝ᵥ v=1) (w : κ → ℝ) :
    part F B v w*part F B v w=(w ⬝ᵥ w) • (1:Op α) := by
  rw [part,(h.mix_cross _ _).squared,h.left.mix_square,h.right.mix_square,hv,
    one_mul,one_smul,one_mul,neg_one_mul,neg_smul,neg_neg]
#print axioms Axis.mix_square
#print axioms Axis.mix_anti
#print axioms skewly.both
#print axioms skewly.sign
#print axioms skewly.squared
#print axioms Frame.part_symm
#print axioms Frame.part_sq
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α ι κ : Type} [Fintype α] [DecidableEq α] [Fintype ι] [Fintype κ]
  {F : ι → Op α} {B : κ → Op α}

theorem Frame.same_anti (h : Frame F B) (v : ι → ℝ) (w : κ → ℝ) :
    skewly (mix F v) (part F B v w) := (h.mix_cross v w).sign

theorem Frame.other_left (h : Frame F B) {u v : ι → ℝ} (e : u ⬝ᵥ v=0) (w : κ → ℝ) :
    mix F u*part F B v w=part F B v w*mix F u :=
  (h.left.mix_anti e).both (h.mix_cross u w)

theorem Frame.other_right (h : Frame F B) {z w : κ → ℝ} (e : z ⬝ᵥ w=0) (v : ι → ℝ) :
    mix B z*part F B v w=part F B v w*mix B z :=
  (h.mix_cross v z).reverse.both (h.right.mix_anti e)

theorem Frame.commute (h : Frame F B) {u v : ι → ℝ} {z w : κ → ℝ}
    (e : u ⬝ᵥ v=0) (d : z ⬝ᵥ w=0) :
    part F B u z*part F B v w=part F B v w*part F B u z := by
  change (mix F u*mix B z)*_= _*(mix F u*mix B z)
  rw [mul_assoc,h.other_right d,←mul_assoc,h.other_left e,mul_assoc]
#print axioms Frame.same_anti
#print axioms Frame.other_left
#print axioms Frame.other_right
#print axioms Frame.commute
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
variable {n : ℕ}

noncomputable def grad (v : Fin (n+1) → ℝ) (j : Fin n) := v j.castSucc-v j.succ

theorem right_steps (f : Fin (n+1) → Fin (n+1) → ℝ) :
    (∑ i,∑ j,step i j*f i j)=∑ i : Fin n,f i.castSucc i.succ := by
  rw [Fin.sum_univ_castSucc]
  have ht := next_term (Fin.last n) (f (Fin.last n))
  simp only [Fin.val_last,dite_true] at ht
  rw [ht,add_zero]
  apply sum_congr rfl
  intro i _
  rw [next_term i.castSucc (f i.castSucc),dite_eq_right (show i.castSucc.val+1≠n+1 by simp [i.isLt.ne])]
  rfl

theorem grad_dot (u v : Fin (n+1) → ℝ) :
    grad u ⬝ᵥ grad v=2*(u ⬝ᵥ line (n+1) *ᵥ v) := by
  have h : u ⬝ᵥ line (n+1) *ᵥ v=(∑ i,∑ j,step i j*((u i-u j)*(v i-v j)))/2 := by
    change ∑ i,u i*(line _ *ᵥ v) i = _
    simp only [difference_action,←mul_div_assoc,mul_add,mul_sum,←sum_div,sum_add_distrib]
    rw [sum_comm (f:=fun i j => u i*(step j i*(v i-v j))),←sum_add_distrib]
    congr 1
    apply sum_congr rfl
    intro i _
    rw [←sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  rw [h,mul_div_cancel₀ _ (two_ne_zero' ℝ)]
  exact (right_steps (fun i j => (u i-u j)*(v i-v j))).symm

noncomputable def basisVec (i : Fin n) :=
    (Real.sqrt (column i ⬝ᵥ column i))⁻¹ • column i

theorem unit_vec (i : Fin n) : basisVec i ⬝ᵥ basisVec i=1 := by
  have hp := lt_of_le_of_ne (dot_pos _) (Ne.symm (mt dotProduct_self_eq_zero.mp (by_index i).1))
  rw [basisVec,dotProduct_smul,smul_dotProduct,smul_eq_mul,smul_eq_mul,
    ←mul_assoc,←pow_two,inv_pow,Real.sq_sqrt hp.le,inv_mul_cancel₀ hp.ne']

theorem orth_vec (i j : Fin n) (h : i≠j) : basisVec i ⬝ᵥ basisVec j=0 := by
  rw [basisVec,basisVec,dotProduct_smul,smul_dotProduct,orthogonal i j h,smul_zero,smul_zero]

theorem grad_pair (i j : Fin (n+1)) :
    grad (basisVec i) ⬝ᵥ grad (basisVec j)=2*(value j*(basisVec i ⬝ᵥ basisVec j)) := by
  rw [grad_dot]
  have hm : line (n+1) *ᵥ basisVec j=value j • basisVec j := by
    rw [basisVec,mulVec_smul,(by_index j).2,smul_comm]
  rw [hm,dotProduct_smul,smul_eq_mul]
#print axioms right_steps
#print axioms grad_dot
#print axioms unit_vec
#print axioms orth_vec
#print axioms grad_pair
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
variable {n : ℕ}

theorem rows_basis (i j : Fin n) :
    (∑ k : Fin n,basisVec k i*basisVec k j)=if i=j then (1:ℝ) else 0 := by
  let O : Op (Fin n) := Matrix.of fun k i => basisVec k i
  have h : O*Oᵀ=1 := by
    ext k l
    rw [Matrix.one_apply,Matrix.mul_apply]
    change basisVec k ⬝ᵥ basisVec l=_
    by_cases e : k=l
    · subst l
      rw [unit_vec,ite_eq_left rfl]
    rw [orth_vec k l e,ite_eq_right e]
  have e := (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp h
  have he := congrFun (congrFun e i) j
  rw [Matrix.mul_apply,Matrix.one_apply] at he
  exact he

noncomputable def sigma (i : Fin n) := 2*Real.sin (freq n i.val/2)

theorem sigma_nonneg (i : Fin n) : 0≤sigma i := by
  apply mul_nonneg (by norm_num)
  exact Real.sin_nonneg_of_nonneg_of_le_pi (by unfold freq; positivity)
    (by linarith [freq_limit i.isLt,Real.pi_pos])

theorem sigma_sq (i : Fin n) : sigma i^2 = 2*value i := by
  have h := Real.cos_two_mul' (freq n i.val/2)
  rw [mul_div_cancel₀ _ (two_ne_zero' ℝ)] at h
  unfold sigma value level
  nlinarith [Real.sin_sq_add_cos_sq (freq n i.val/2)]

theorem grad_norm (i : Fin (n+1)) :
    grad (basisVec i) ⬝ᵥ grad (basisVec i) = sigma i^2 := by
  rw [grad_pair,unit_vec,sigma_sq,mul_one]

theorem grad_ortho {i j : Fin (n+1)} (e : i≠j) :
    grad (basisVec i) ⬝ᵥ grad (basisVec j)=0 := by
  rw [grad_pair,orth_vec i j e,mul_zero,mul_zero]
#print axioms rows_basis
#print axioms sigma_nonneg
#print axioms sigma_sq
#print axioms grad_norm
#print axioms grad_ortho
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α : Type} {n : ℕ} [Fintype α] [DecidableEq α]

omit [Fintype α] [DecidableEq α] in
theorem recover (F : Fin n → Op α) (i : Fin n) :
    (∑ k : Fin n,basisVec k i • mix F (basisVec k))=F i := by
  simp only [mix,Finset.smul_sum,smul_smul]
  rw [sum_comm]
  simp only [←sum_smul,rows_basis,ite_smul,one_smul,zero_smul,Finset.sum_ite_eq,
    mem_univ,ite_true]

theorem reassemble (F : Fin (n+1) → Op α) (B : Fin n → Op α) :
    (∑ k : Fin (n+1),part F B (basisVec k) (grad (basisVec k)))=
      ∑ j : Fin n,(F j.castSucc-F j.succ)*B j := by
  have h (k : Fin (n+1)) : part F B (basisVec k) (grad (basisVec k))=
      ∑ j : Fin n, (grad (basisVec k) j • mix F (basisVec k))*B j := by
    simp only [part,mix,mul_sum,mul_smul_comm,smul_mul_assoc]
  simp_rw [h]
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  simp only [←sum_mul,grad,sub_smul,sum_sub_distrib,recover]

noncomputable def mode (k : Fin (n+1)) :=
    part (@evenOp n) oddOp (basisVec k) (grad (basisVec k))

noncomputable def invert (k : Fin (n+1)) :=
    mix (@evenOp n) (basisVec k)

theorem mode_sum (n : ℕ) : ∑ k : Fin (n+1),mode k=pathSum n := by
  rw [path_product]
  exact reassemble _ _

theorem mode_symm (k : Fin (n+1)) : (mode k)ᵀ=mode k :=
    (chain_frame n).part_symm _ _

theorem mode_sq (k : Fin (n+1)) : mode k*mode k=(sigma k^2) • (1:Op (Word (2*n+1))) := by
  rw [mode,(chain_frame n).part_sq (unit_vec _),grad_norm]

theorem invert_sq (k : Fin (n+1)) : invert k*invert k=1 := by
  rw [invert,(chain_frame n).left.mix_square,unit_vec,one_mul,one_smul]

theorem mode_commute (k l : Fin (n+1)) (h : k≠l) : mode k*mode l=mode l*mode k :=
    (chain_frame n).commute (orth_vec k l h) (grad_ortho h)

theorem invert_commute (k l : Fin (n+1)) (h : k≠l) : invert k*mode l=mode l*invert k :=
    (chain_frame n).other_left (orth_vec k l h) _

theorem invert_same (k : Fin (n+1)) : skewly (invert k) (mode k) :=
    (chain_frame n).same_anti _ _
#print axioms recover
#print axioms reassemble
#print axioms mode_sum
#print axioms mode_symm
#print axioms mode_sq
#print axioms invert_sq
#print axioms mode_commute
#print axioms invert_commute
#print axioms invert_same
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
variable {α ι : Type} [Fintype α] [DecidableEq α] {X Y : Op α} {r : ℝ} {x : α → ℝ}

omit [DecidableEq α] in
theorem move_operator (e : X*Y=Y*X) (hx : X *ᵥ x=r • x) :
    X *ᵥ (Y *ᵥ x)=r • (Y *ᵥ x) := by
  rw [mulVec_mulVec,e,←mulVec_mulVec,hx,mulVec_smul]

theorem nonzero_move (e : Y*Y=1) (hx : x≠0) : Y *ᵥ x≠0 := by
  intro h
  exact hx (by rw [←one_mulVec x,←e,←mulVec_mulVec,h,mulVec_zero])

omit [DecidableEq α] in
theorem reverse_value (e : skewly Y X) (hx : X *ᵥ x= -(r • x)) :
    X *ᵥ (Y *ᵥ x)=r • (Y *ᵥ x) := by
  have h := e.reverse
  rw [skewly] at h
  rw [mulVec_mulVec,h,neg_mulVec,←mulVec_mulVec,hx,mulVec_neg,neg_neg,mulVec_smul]

theorem raise_value (e : X*X=r^2 • (1:Op α)) (x : α → ℝ) :
    X *ᵥ (X *ᵥ x+r • x)=r • (X *ᵥ x+r • x) := by
  rw [mulVec_add,mulVec_mulVec,e,smul_mulVec,one_mulVec,mulVec_smul,smul_add,smul_smul,
    pow_two,add_comm]

theorem attain_joint [Nonempty α] [DecidableEq ι] (F G : ι → Op α) (t : ι → ℝ)
    (hs : ∀ i,F i*F i=t i^2 • (1:Op α)) (hi : ∀ i,G i*G i=1)
    (ha : ∀ i,skewly (G i) (F i)) (hp : ∀ i j,i≠j → F i*F j=F j*F i)
    (hm : ∀ i j,i≠j → G i*F j=F j*G i) (s : Finset ι) :
    ∃ x : α → ℝ,x≠0 ∧ ∀ i∈s,F i *ᵥ x=t i • x := by
  induction s using Finset.induction_on with
  | empty => exact ⟨1,one_ne_zero,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x,hx,he⟩ := ih
    by_cases hz : F j *ᵥ x+t j • x=0
    · refine ⟨G j *ᵥ x,nonzero_move (hi _) hx,?_⟩
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact reverse_value (ha _) (eq_neg_of_add_eq_zero_left hz)
      exact move_operator (hm j i (by rintro rfl; contradiction)).symm (he i h)
    refine ⟨_,hz,?_⟩
    intro i h
    rcases mem_insert.mp h with e|h
    · subst i
      exact raise_value (hs _) _
    rw [mulVec_add,move_operator (hp i j (by rintro rfl; contradiction)) (he i h),
      mulVec_smul,he i h,smul_add,smul_comm (t j) (t i)]
#print axioms move_operator
#print axioms nonzero_move
#print axioms reverse_value
#print axioms raise_value
#print axioms attain_joint
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
variable {α ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {X : Op α} {r : ℝ}

structure TopValue (X : Op α) (r : ℝ) : Prop where
  symm : Xᵀ=X
  bound : ∀ x : α → ℝ, x ⬝ᵥ X *ᵥ x ≤ r*(x ⬝ᵥ x)
  attain : ∃ x : α → ℝ,x≠0 ∧ X *ᵥ x=r • x

theorem square_bound (h : Xᵀ=X) (e : X*X=r^2 • (1:Op α)) (hr : 0≤r)
    (x : α → ℝ) : x ⬝ᵥ X *ᵥ x ≤ r*(x ⬝ᵥ x) := by
  have he : (X *ᵥ x) ⬝ᵥ (X *ᵥ x)=r^2*(x ⬝ᵥ x) := by
    rw [←symmetry_dot _ h x (X *ᵥ x),mulVec_mulVec,e,smul_mulVec,one_mulVec,
      dotProduct_smul,smul_eq_mul]
  have hc : (x ⬝ᵥ X *ᵥ x)^2≤QubitExchange.sq x*QubitExchange.sq (X *ᵥ x) := by
    rw [dot_sq,dot_sq]
    exact sum_mul_sq_le_sq_mul_sq univ x (X *ᵥ x)
  rw [QubitExchange.sq,QubitExchange.sq,he] at hc
  apply le_of_sq_le_sq _ (mul_nonneg hr (dot_pos x))
  exact hc.trans_eq (by ring)

theorem top_commuting [Nonempty α] (F G : ι → Op α) (t : ι → ℝ)
    (ht : ∀ i,0≤t i) (hf : ∀ i,(F i)ᵀ=F i)
    (hs : ∀ i,F i*F i=t i^2 • (1:Op α)) (hi : ∀ i,G i*G i=1)
    (ha : ∀ i,skewly (G i) (F i)) (hp : ∀ i j,i≠j → F i*F j=F j*F i)
    (hm : ∀ i j,i≠j → G i*F j=F j*G i) : TopValue (∑ i,F i) (∑ i,t i) := by
  classical
  refine ⟨by simp only [transpose_sum,hf],?_,?_⟩
  · intro x
    rw [sum_mulVec,dotProduct_sum,sum_mul]
    exact sum_le_sum fun i _ => square_bound (hf i) (hs i) (ht i) x
  obtain ⟨x,hx,he⟩ := attain_joint F G t hs hi ha hp hm univ
  refine ⟨x,hx,?_⟩
  rw [sum_mulVec,sum_smul]
  exact sum_congr rfl he

theorem path_top (n : ℕ) : TopValue (pathSum n) (∑ i : Fin (n+1),sigma i) := by
  rw [←mode_sum]
  exact top_commuting mode invert sigma sigma_nonneg mode_symm mode_sq invert_sq
    invert_same mode_commute invert_commute
#print axioms square_bound
#print axioms top_commuting
#print axioms path_top
end StageTest

namespace StageTest
open Finset

open Real QubitExchange
variable {n : ℕ}

noncomputable def angle (n : ℕ) := π/(4*(n:ℝ))

noncomputable def height (n : ℕ) := cos (angle n)/sin (angle n)

theorem telescoping (t : ℝ) (m : ℕ) :
    (∑ i∈range m,2*sin (2*(i:ℝ)*t))*sin t=cos t-cos (2*m*t-t) := by
  induction m with
  | zero => simp
  | succ i ih =>
    rw [sum_range_succ,add_mul,ih,Nat.cast_succ,show 2*((i:ℝ)+1)*t-t=2*i*t+t by ring,
      Real.cos_sub,Real.cos_add]
    ring

theorem scaled_angle (h : 0<n) : 2*n*angle n=π/2 := by
  have hn : (n:ℝ)≠0 := by positivity
  unfold angle
  field_simp
  norm_num

theorem sin_angle (h : 0<n) : 0<sin (angle n) := by
  apply Real.sin_pos_of_pos_of_lt_pi
  · unfold angle; positivity
  have ho : (1:ℝ)≤n := by exact_mod_cast h
  unfold angle
  rw [div_lt_iff₀ (by positivity)]
  nlinarith [Real.pi_pos]

theorem exact_total (h : 0<n) : (∑ k : Fin n,sigma k)=height n-1 := by
  have he (k : Fin n) : sigma k=2*sin (2*(k.val:ℝ)*angle n) := by
    unfold sigma freq angle
    congr 2
    ring
  simp_rw [he]
  rw [Fin.sum_univ_eq_sum_range (fun i => 2*sin (2*(i:ℝ)*angle n))]
  apply mul_right_cancel₀ (sin_angle h).ne'
  rw [telescoping,scaled_angle h,Real.cos_pi_div_two_sub,height,sub_mul,
    div_mul_cancel₀ _ (sin_angle h).ne',one_mul]

theorem path_formula (n : ℕ) : TopValue (pathSum n) (height (n+1)-1) := by
  rw [←exact_total (by omega : 0<n+1)]
  exact path_top n
#print axioms telescoping
#print axioms scaled_angle
#print axioms sin_angle
#print axioms exact_total
#print axioms path_formula
end StageTest

namespace StageTest
open Finset

open Polynomial

noncomputable def tracePoly : ℕ → ℤ[X]
  | 0 => X
  | k+1 => tracePoly k ^ 2 - C 2

theorem iter_degree (k : ℕ) : (tracePoly k).natDegree=2^k := by
  induction k with
  | zero => simp [tracePoly]
  | succ k ih =>
    rw [tracePoly,natDegree_sub_C,natDegree_pow,ih,pow_succ,mul_comm]

theorem iter_monic (k : ℕ) : (tracePoly k).Monic := by
  induction k with
  | zero => exact monic_X
  | succ k ih =>
    rw [tracePoly]
    apply (ih.pow 2).sub_of_left
    apply lt_of_le_of_lt degree_C_le
    rw [←natDegree_pos_iff_degree_pos,natDegree_pow,iter_degree]
    positivity

theorem iter_even (k : ℕ) :
    (tracePoly k).map (Int.castRingHom (ZMod 2))=X^(2^k) := by
  induction k with
  | zero => simp [tracePoly]
  | succ k ih =>
    rw [tracePoly,Polynomial.map_sub,Polynomial.map_pow,map_C,ih,←pow_mul,←pow_succ]
    have h : Int.castRingHom (ZMod 2) 2=0 := by decide
    rw [h,map_zero,sub_zero]

theorem iter_constant (k : ℕ) :
    (tracePoly (k+1)).coeff 0=(-2:ℤ) ∨ (tracePoly (k+1)).coeff 0=2 := by
  induction k with
  | zero => left; norm_num [tracePoly,pow_two,mul_coeff_zero]
  | succ k ih =>
    right
    rw [tracePoly,coeff_sub,pow_two,mul_coeff_zero,coeff_C_zero]
    rcases ih with h|h <;> rw [h] <;> norm_num
#print axioms iter_degree
#print axioms iter_monic
#print axioms iter_even
#print axioms iter_constant
end StageTest

namespace StageTest
open Finset

open Polynomial

theorem iter_two (k i : ℕ) (hi : i<2^k) : (2:ℤ)∣(tracePoly k).coeff i := by
  have h := congrArg (fun p : (ZMod 2)[X] => p.coeff i) (iter_even k)
  simp only [coeff_map,Int.coe_castRingHom,coeff_X_pow,ite_eq_right hi.ne] at h
  exact (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).mp h

theorem iter_irreducible (k : ℕ) : Irreducible (tracePoly (k+1)) := by
  apply irreducible_of_eisenstein_criterion (Ideal.isPrime_span_singleton_of_prime Int.prime_two)
  · rw [(iter_monic _).leadingCoeff,Ideal.mem_span_singleton]
    norm_num
  · intro i hi
    rw [Ideal.mem_span_singleton]
    rw [coe_lt_degree,iter_degree] at hi
    exact iter_two _ _ hi
  · rw [←natDegree_pos_iff_degree_pos,iter_degree]
    positivity
  · rw [Ideal.span_singleton_pow,Ideal.mem_span_singleton]
    rcases iter_constant k with h|h <;> rw [h] <;> norm_num
  exact (iter_monic _).isPrimitive

noncomputable def rationalPoly (k : ℕ) : ℚ[X] := (tracePoly k).map (Int.castRingHom ℚ)

theorem rational_degree (k : ℕ) : (rationalPoly k).natDegree=2^k := by
  rw [rationalPoly,(iter_monic _).natDegree_map,iter_degree]

theorem rational_monic (k : ℕ) : (rationalPoly k).Monic := (iter_monic k).map _

theorem rational_irred (k : ℕ) : Irreducible (rationalPoly (k+1)) :=
  (IsPrimitive.Int.irreducible_iff_irreducible_map_cast (iter_monic _).isPrimitive).mp
    (iter_irreducible k)
#print axioms iter_two
#print axioms iter_irreducible
#print axioms rational_degree
#print axioms rational_monic
#print axioms rational_irred
end StageTest

namespace StageTest
open Finset

open Polynomial Real

noncomputable def root (n : ℕ) := 2*cos (2*angle n)

theorem iterate_trig (t : ℝ) (k : ℕ) :
    aeval (2*cos t) (rationalPoly k)=2*cos ((2:ℝ)^k*t) := by
  induction k with
  | zero => simp [rationalPoly,tracePoly]
  | succ k ih =>
    have e : rationalPoly (k+1)=rationalPoly k^2-C 2 := by
      simp [rationalPoly,tracePoly,map_ofNat]
    rw [e,map_sub,map_pow,ih,aeval_C,pow_succ' (2:ℝ) k,mul_assoc (2:ℝ) _ t,Real.cos_two_mul]
    norm_num
    ring

theorem root_vanish (k : ℕ) : aeval (root (2^k)) (rationalPoly k)=0 := by
  rw [root,iterate_trig,mul_left_comm,←mul_assoc]
  have h := scaled_angle (by positivity : 0<(2:ℕ)^k)
  push_cast at h
  rw [h,Real.cos_pi_div_two,mul_zero]

theorem root_integral (k : ℕ) : IsIntegral ℚ (root (2^k)) :=
    ⟨rationalPoly k,rational_monic k,root_vanish k⟩

theorem root_minpoly (k : ℕ) :
    rationalPoly (k+1)=minpoly ℚ (root (2^(k+1))) :=
  minpoly.eq_of_irreducible_of_monic (rational_irred _) (root_vanish _) (rational_monic _)

theorem root_degree (k : ℕ) :
    (minpoly ℚ (root (2^(k+1)))).natDegree=2^(k+1) := by
  rw [←root_minpoly,rational_degree]
#print axioms iterate_trig
#print axioms root_vanish
#print axioms root_integral
#print axioms root_minpoly
#print axioms root_degree
end StageTest

namespace StageTest
open Finset

open Real
variable {n : ℕ}

theorem root_recover (h : 0<n) :
    root n=2*((height n)^2-1)/((height n)^2+1) := by
  have h0 := sin_angle h
  rw [root,Real.cos_two_mul',height]
  have he := Real.sin_sq_add_cos_sq (angle n)
  rw [eq_div_iff (by positivity)]
  field_simp
  linear_combination (cos (angle n)^2-sin (angle n)^2)*he

theorem height_recover (h : 0<n) :
    height n=(1+cos (2*angle n))/sin (2*angle n) := by
  have hs := sin_angle h
  have hc : 0<cos (angle n) := by
    have hp : 0<angle n := by unfold angle; positivity
    have hn : (1:ℝ)≤n := by exact_mod_cast h
    apply Real.cos_pos_of_mem_Ioo
    refine ⟨by linarith [Real.pi_pos],?_⟩
    nlinarith [scaled_angle h,mul_le_mul_of_nonneg_right hn hp.le]
  rw [height,Real.cos_two_mul,Real.sin_two_mul]
  field_simp
  ring

theorem sine_multiple (h : 0<n) :
    sin (2*angle n)=cos (((n-1:ℕ):ℝ)*(2*angle n)) := by
  rw [Nat.cast_sub h,Nat.cast_one,show ((n:ℝ)-1)*(2*angle n)=2*n*angle n-2*angle n by ring,
    scaled_angle h,Real.cos_pi_div_two_sub]

theorem nat_cos (t : ℝ) (j : ℕ) :
    cos (((j:ℝ)+1+1)*t)=2*cos t*cos (((j:ℝ)+1)*t)-cos ((j:ℝ)*t) := by
  have hc := Real.cos_sub (((j:ℝ)+1)*t) t
  rw [show ((j:ℝ)+1)*t-t=(j:ℝ)*t by ring] at hc
  rw [show ((j:ℝ)+1+1)*t=((j:ℝ)+1)*t+t by ring,Real.cos_add,hc]
  ring
#print axioms root_recover
#print axioms height_recover
#print axioms sine_multiple
#print axioms nat_cos
end StageTest

namespace StageTest
open Finset

open Real IntermediateField
variable {n : ℕ}
abbrev FieldIn := IntermediateField ℚ ℝ

theorem two_in (K : FieldIn) : (2:ℝ) ∈ K := by
  simp

theorem all_cos (K : FieldIn) {t : ℝ} (h : cos t ∈ K) (i : ℕ) :
    cos ((i:ℝ)*t) ∈ K ∧ cos (((i:ℝ)+1)*t) ∈ K := by
  induction i with
  | zero => simpa using And.intro K.one_mem h
  | succ i ih =>
    rw [Nat.cast_succ,nat_cos]
    exact ⟨ih.2,K.sub_mem (K.mul_mem (K.mul_mem (two_in K) h) ih.2) ih.1⟩

theorem height_in (K : FieldIn) (h : 0<n) (hr : root n ∈ K) : height n ∈ K := by
  have hc : cos (2*angle n) ∈ K := by
    have e := K.div_mem hr (two_in K)
    rwa [root,mul_div_cancel_left₀ _ (two_ne_zero' ℝ)] at e
  rw [height_recover h,sine_multiple h]
  exact K.div_mem (K.add_mem K.one_mem hc) (all_cos K hc _).1

theorem root_in (K : FieldIn) (h : 0<n) (hh : height n ∈ K) : root n ∈ K := by
  rw [root_recover h]
  have e := K.pow_mem hh 2
  exact K.div_mem (K.mul_mem (two_in K) (K.sub_mem e K.one_mem)) (K.add_mem e K.one_mem)

theorem field_eq (h : 0<n) : ℚ⟮height n⟯=ℚ⟮root n⟯ := by
  apply le_antisymm
  · exact adjoin_simple_le_iff.mpr (height_in _ h (mem_adjoin_simple_self _ _))
  exact adjoin_simple_le_iff.mpr (root_in _ h (mem_adjoin_simple_self _ _))

theorem equal_degree {x y : ℝ} (h : ℚ⟮x⟯=ℚ⟮y⟯) (hy : IsIntegral ℚ y) :
    IsIntegral ℚ x ∧ (minpoly ℚ x).natDegree=(minpoly ℚ y).natDegree := by
  have hf : FiniteDimensional ℚ ℚ⟮x⟯ := by rw [h];exact adjoin.finiteDimensional hy
  have hx : IsIntegral ℚ x :=
    (IsIntegral.of_finite ℚ (⟨x,mem_adjoin_simple_self _ _⟩ : ℚ⟮x⟯)).map ℚ⟮x⟯.val
  refine ⟨hx,?_⟩
  rw [←adjoin.finrank hx,←adjoin.finrank hy,h]

theorem height_degree (k : ℕ) :
    IsIntegral ℚ (height (2^(k+1))) ∧
    (minpoly ℚ (height (2^(k+1)))).natDegree=2^(k+1) := by
  have e := equal_degree (field_eq (by positivity : 0<(2:ℕ)^(k+1))) (root_integral (k+1))
  exact ⟨e.1,e.2.trans (root_degree k)⟩
#print axioms two_in
#print axioms all_cos
#print axioms height_in
#print axioms root_in
#print axioms field_eq
#print axioms equal_degree
#print axioms height_degree
end StageTest

namespace StageTest
open Finset

open Polynomial Matrix IntermediateField

theorem field_affine (x : ℝ) (a b : ℚ) (hb : b≠0) : ℚ⟮(a:ℝ)+(b:ℝ)*x⟯=ℚ⟮x⟯ := by
  have hr (K : FieldIn) (q : ℚ) : (q:ℝ) ∈ K := by simp
  apply le_antisymm
  · apply adjoin_simple_le_iff.mpr
    exact add_mem (hr _ a) (mul_mem (hr _ b) (mem_adjoin_simple_self _ _))
  apply adjoin_simple_le_iff.mpr
  let K := ℚ⟮(a:ℝ)+(b:ℝ)*x⟯
  have he := K.div_mem (K.sub_mem (mem_adjoin_simple_self _ _) (hr K a)) (hr K b)
  rwa [add_sub_cancel_left,mul_div_cancel_left₀ _ (by exact_mod_cast hb : (b:ℝ)≠0)] at he

theorem affine_degree (x : ℝ) (hx : IsIntegral ℚ x) (a b : ℚ) (hb : b≠0) :
    IsIntegral ℚ ((a:ℝ)+(b:ℝ)*x) ∧
      (minpoly ℚ ((a:ℝ)+(b:ℝ)*x)).natDegree=(minpoly ℚ x).natDegree :=
    equal_degree (field_affine _ _ _ hb) hx

theorem rational_eigen {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) (t : ℝ) {x : α → ℝ} (hx : x≠0)
    (he : (M.map (algebraMap ℚ ℝ)) *ᵥ x=t • x) :
    (minpoly ℚ t).natDegree ≤ Fintype.card α := by
  have hp : aeval t M.charpoly=0 := by
    rw [aeval_def,eval₂_eq_eval_map,←Matrix.charpoly_map,Matrix.eval_charpoly,
      ←Matrix.exists_mulVec_eq_zero_iff]
    refine ⟨x,hx,?_⟩
    rw [sub_mulVec,he,scalar_apply]
    ext i
    simp
  have h := natDegree_le_of_dvd (minpoly.dvd ℚ t hp) M.charpoly_monic.ne_zero
  rwa [Matrix.charpoly_natDegree_eq_dim] at h

theorem degree_obstruction {α : Type} [Fintype α] [DecidableEq α]
    (M : Matrix α α ℚ) (k : ℕ) (a b : ℚ) (hb : b≠0)
    (ht : TopValue (M.map (algebraMap ℚ ℝ)) ((a:ℝ)+(b:ℝ)*height (2^(k+1)))) :
    2^(k+1) ≤ Fintype.card α := by
  obtain ⟨v,hv,he⟩ := ht.attain
  have hd := rational_eigen M _ hv he
  obtain ⟨hi,hp⟩ := height_degree k
  rwa [(affine_degree _ hi a b hb).2,hp] at hd
#print axioms field_affine
#print axioms affine_degree
#print axioms rational_eigen
#print axioms degree_obstruction
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
variable {n : ℕ}

theorem sigma_le (k : Fin n) : sigma k≤2 := by
  unfold sigma
  linarith [Real.sin_le_one (freq n k.val/2)]

theorem squared_trace (n : ℕ) :
    (∑ k : Fin (n+1),sigma k^2)=2*(n:ℝ) := by
  have he (i : Fin n) :
      (∑ k : Fin (n+1),grad (basisVec k) i*grad (basisVec k) i)=2 := by
    have e (x y : ℝ) : (x-y)*(x-y)=x*x-x*y-y*x+y*y := by ring
    have hv : i.castSucc≠i.succ := by simp [Fin.ext_iff]
    simp only [grad,e,sum_add_distrib,sum_sub_distrib,rows_basis,ite_eq_right hv,ite_eq_right hv.symm]
    norm_num
  simp only [←grad_norm,dotProduct]
  rw [sum_comm]
  simp_rw [he]
  simp [mul_comm]

theorem height_window (n : ℕ) : (n:ℝ)≤height (n+1)-1 ∧ height (n+1)-1≤2*n := by
  rw [←exact_total (by omega : 0<n+1)]
  constructor
  · have he : (∑ k : Fin (n+1),sigma k^2)≤∑ k : Fin (n+1),2*sigma k :=
      sum_le_sum (fun k _ => by nlinarith [sigma_nonneg k,sigma_le k])
    rw [squared_trace,←mul_sum] at he
    linarith
  have hz : sigma (0:Fin (n+1))=0 := by simp [sigma,freq]
  rw [Fin.sum_univ_succ,hz,zero_add]
  calc
    _ ≤ ∑ _ : Fin n,(2:ℝ) := sum_le_sum (fun _ _ => sigma_le _)
    _ = _ := by simp [mul_comm]
#print axioms sigma_le
#print axioms squared_trace
#print axioms height_window
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α : Type} [Fintype α] [DecidableEq α] {P X : Op α} {r : ℝ}

structure Binary (P : Op α) : Prop where
  symm : Pᵀ=P
  twice : P*P=1

theorem Binary.negate (h : Binary P) : Binary (-P) :=
    ⟨by rw [transpose_neg,h.symm],by rw [neg_mul_neg,h.twice]⟩

noncomputable def plus (P : Op α) := (1/2:ℝ) • ((1:Op α)+P)

theorem Binary.symmetric (h : Binary P) : (plus P)ᵀ=plus P := by
  rw [plus,transpose_smul,transpose_add,transpose_one,h.symm]

theorem Binary.projector (h : Binary P) : plus P*plus P=plus P := by
  have e : ((1:Op α)+P)*(1+P)=(2:ℝ) • (1+P) := by
    rw [add_mul,one_mul,mul_add,mul_one,h.twice,two_smul,add_comm P]
  rw [plus,smul_mul_assoc,mul_smul_comm,e,smul_smul,smul_smul]
  norm_num

theorem Binary.positive (h : Binary P) (x : α → ℝ) : 0≤x ⬝ᵥ plus P *ᵥ x := by
  have e := QubitExchange.dot_pos (plus P *ᵥ x)
  rwa [←QubitExchange.symmetry_dot _ h.symmetric x (plus P *ᵥ x),mulVec_mulVec,
    h.projector] at e

omit [Fintype α] in
theorem complementary (P : Op α) : plus P+plus (-P)=1 := by
  rw [plus,plus,←smul_add,show (1:Op α)+P+(1+-P)=(2:ℝ) • (1:Op α) by
    rw [two_smul]; abel,smul_smul]
  norm_num

theorem TopValue.affine (h : TopValue X r) (a b : ℝ) (hb : 0≤b) :
    TopValue (a • (1:Op α)+b • X) (a+b*r) := by
  refine ⟨by rw [transpose_add,transpose_smul,transpose_one,transpose_smul,h.symm],?_,?_⟩
  · intro x
    rw [add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,
      dotProduct_smul,smul_eq_mul,smul_eq_mul,add_mul,mul_assoc b]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.bound x) hb)
  obtain ⟨x,hx,he⟩ := h.attain
  refine ⟨x,hx,?_⟩
  rw [add_mulVec,smul_mulVec,one_mulVec,smul_mulVec,he,add_smul,smul_smul]
#print axioms Binary.negate
#print axioms Binary.symmetric
#print axioms Binary.projector
#print axioms Binary.positive
#print axioms complementary
#print axioms TopValue.affine
end StageTest

namespace StageTest
open Finset

open Matrix
variable {n : ℕ}

abbrev Edge (n : ℕ) := Fin n × Bool
abbrev Data (n : ℕ) := Word (2*n+1)

noncomputable def reading (e : Edge n) :=
    probe (2*n+1) (2*e.1.val+if e.2 then 1 else 0)

theorem chain_binary (j : Fin (n+1)) (i : Fin n) : Binary (evenOp j*oddOp i) := by
  have h := chain_frame n
  constructor
  · rw [transpose_mul,h.left.tr,h.right.tr,neg_one_smul,one_smul,neg_mul]
    exact (h.cross j i).symm
  rw [(h.cross j i).squared,h.left.sq,h.right.sq,one_smul,neg_one_smul,one_mul,neg_neg]

theorem read_binary (e : Edge n) : Binary (reading e) := by
  rcases e with ⟨i,_|_⟩
  · have h := chain_binary i.castSucc i
    rw [first_product] at h
    exact h
  have h := (chain_binary i.succ i).negate
  rw [second_product,neg_neg] at h
  exact h

theorem edge_card (n : ℕ) : Fintype.card (Edge n)=2*n := by
  simp [Edge,mul_comm]

theorem sum_reading (n : ℕ) : (∑ e : Edge n,reading e)=pathSum n := by
  simp only [Fintype.sum_prod_type,Fintype.sum_bool,reading,pathSum,ite_true,Bool.false_eq_true,
    ite_false,zero_add,add_comm]

noncomputable def average {ι α : Type} [Fintype ι] (X : ι → Op α) :=
    (Fintype.card ι:ℝ)⁻¹ • (∑ i,X i)

theorem average_reading (h : 0<n) :
    average (fun e : Edge n => plus (reading e))=
      (1/2:ℝ) • (1:Op (Data n))+(1/(4*(n:ℝ))) • pathSum n := by
  have hn : (n:ℝ)≠0 := by positivity
  simp only [average,plus,←Finset.smul_sum,sum_add_distrib,sum_reading,sum_const,card_univ,
    edge_card,←Nat.cast_smul_eq_nsmul ℝ,smul_add,smul_smul,Nat.cast_mul,Nat.cast_ofNat]
  congr 2 <;> field_simp
  norm_num

noncomputable def optimum (n : ℕ) := 1/2+(height (n+1)-1)/(4*n)

theorem data_top (h : 0<n) :
    TopValue (average (fun e : Edge n => plus (reading e))) (optimum n) := by
  rw [average_reading h,optimum,div_eq_inv_mul (height (n+1)-1),←one_div]
  exact (path_formula n).affine _ _ (by positivity)
#print axioms chain_binary
#print axioms read_binary
#print axioms edge_card
#print axioms sum_reading
#print axioms average_reading
#print axioms data_top
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α β : Type} [Fintype α] [Fintype β] [DecidableEq β]

noncomputable def direct (F : β → Op α) : Op (β × α) :=
    Matrix.of fun i j => if i.1=j.1 then F i.1 i.2 j.2 else 0

theorem direct_apply (F : β → Op α) (x : β × α → ℝ) (b : β) (i : α) :
    (direct F *ᵥ x) (b,i)=(F b *ᵥ fun j => x (b,j)) i := by
  simp only [direct,mulVec,dotProduct,Fintype.sum_prod_type,of_apply,ite_mul,zero_mul]
  rw [sum_eq_single b]
  · simp
  · intro c _ h
    simp [h.symm]
  · simp

omit [Fintype α] [Fintype β] in
theorem direct_symm {F : β → Op α} (h : ∀ b,(F b)ᵀ=F b) :
    (direct F)ᵀ=direct F := by
  ext ⟨b,i⟩ ⟨c,j⟩
  by_cases e : b=c
  · subst c
    simp only [direct,transpose_apply,of_apply,ite_true]
    exact congrFun (congrFun (h b) i) j
  simp [direct,e,Ne.symm e]

theorem direct_top {F : β → Op α} (b : β) {r : ℝ} (h : TopValue (F b) r)
    (hs : ∀ c,(F c)ᵀ=F c) (hd : ∀ c (x : α → ℝ),x ⬝ᵥ F c *ᵥ x≤x ⬝ᵥ F b *ᵥ x) :
    TopValue (direct F) r := by
  refine ⟨direct_symm hs,?_,?_⟩
  · intro x
    simp only [dotProduct,Fintype.sum_prod_type,direct_apply,mul_sum]
    apply sum_le_sum
    intro c _
    have e := (hd c (fun j => x (c,j))).trans (h.bound _)
    simpa only [dotProduct,mul_sum] using e
  obtain ⟨y,hy,he⟩ := h.attain
  let x : β × α → ℝ := fun p => if p.1=b then y p.2 else 0
  refine ⟨x,?_,?_⟩
  · intro hh
    apply hy
    ext j
    simpa [x] using congrFun hh (b,j)
  ext ⟨c,i⟩
  rw [direct_apply]
  by_cases e : c=b
  · subst c
    simpa [x] using congrFun he i
  simp [x,e,mulVec,dotProduct]
#print axioms direct_apply
#print axioms direct_symm
#print axioms direct_top
end StageTest

namespace StageTest
open Finset

open Matrix
variable {ι α : Type} [Fintype ι] [DecidableEq ι]

abbrev Register (ι : Type) := ι → Bool

noncomputable def radius (c : ℝ) (b : Bool) := (1+(if b then -c else c))/2

noncomputable def lineQ (c s : ℝ) : Op Bool :=
    Matrix.of fun i j => if i=j then radius c i else s/2

theorem line_symmetry (c s : ℝ) : (lineQ c s)ᵀ=lineQ c s := by
  ext i j
  cases i <;> cases j <;> rfl

theorem line_projector (c s : ℝ) (h : c^2+s^2=1) :
    lineQ c s*lineQ c s=lineQ c s := by
  ext i j
  rw [Matrix.mul_apply,Fintype.sum_bool]
  cases i <;> cases j <;> simp [lineQ,radius] <;> nlinarith

theorem line_trace (c s : ℝ) : (lineQ c s).trace=1 := by
  simp [trace,lineQ,radius]
  ring

noncomputable def branch (e : ι) (X : Op α) (c s : ℝ) : Op (Register ι × α) :=
    Matrix.of fun p q =>
      if (∀ i,i≠e → p.1 i=q.1 i) then lineQ c s (p.1 e) (q.1 e)*X p.2 q.2 else 0

theorem sign_pair (e : ι) (X : Op α) (c s : ℝ) :
    branch e X c s+branch e X c (-s)=
      direct (fun b : Register ι => (2*radius c (b e)) • X) := by
  ext ⟨b,i⟩ ⟨d,j⟩
  by_cases h : b=d
  · subst d
    simp [branch,lineQ,direct,two_mul,add_mul]
  by_cases he : ∀ a,a≠e → b a=d a
  · have hd : b e≠d e := by
      intro hx
      apply h
      funext a
      by_cases hc : a=e
      · exact hc ▸ hx
      exact he _ hc
    simp only [branch,lineQ,direct,Matrix.add_apply,of_apply,ite_eq_left he,ite_eq_right hd,ite_eq_right h]
    ring
  simp [branch,direct,he,h]
#print axioms line_symmetry
#print axioms line_projector
#print axioms line_trace
#print axioms sign_pair
end StageTest

namespace StageTest
open Finset

open Matrix
variable {ι α β : Type} [Fintype ι] [DecidableEq β]

theorem combine_direct (F G : β → Op α) (r : ℝ) :
    r • (direct F+direct G)=direct (fun b => r • (F b+G b)) := by
  ext ⟨b,i⟩ ⟨c,j⟩
  by_cases h : b=c <;> simp [direct,h]

theorem average_direct (F : ι → β → Op α) :
    average (fun i => direct (F i))=direct (fun b => average (fun i => F i b)) := by
  ext ⟨b,i⟩ ⟨c,j⟩
  by_cases h : b=c <;> simp [direct,average,h,Matrix.sum_apply]

theorem constant_add {P : ι → Op α} (h : 0<Fintype.card ι) [DecidableEq α] (a c : ℝ) :
    average (fun i => a • (1:Op α)+c • P i)=a • (1:Op α)+c • average P := by
  have hh : (Fintype.card ι:ℝ)≠0 := by positivity
  rw [average,average,sum_add_distrib,sum_const,←Nat.cast_smul_eq_nsmul ℝ,card_univ,
    ←Finset.smul_sum,smul_add,inv_smul_smul₀ hh,smul_comm]

variable [Fintype α]

omit [Fintype α] in
theorem average_symmetric {P : ι → Op α} (h : ∀ i,(P i)ᵀ=P i) :
    (average P)ᵀ=average P := by
  simp only [average,transpose_smul,transpose_sum,h]

theorem average_mono {P Q : ι → Op α} (h : ∀ i (x : α → ℝ),x ⬝ᵥ P i *ᵥ x≤x ⬝ᵥ Q i *ᵥ x)
    (x : α → ℝ) : x ⬝ᵥ average P *ᵥ x≤x ⬝ᵥ average Q *ᵥ x := by
  simp only [average,smul_mulVec,sum_mulVec,dotProduct_smul,dotProduct_sum,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (sum_le_sum (fun i _ => h i x)) (by positivity)
#print axioms combine_direct
#print axioms average_direct
#print axioms constant_add
#print axioms average_symmetric
#print axioms average_mono
end StageTest

namespace StageTest
open Finset

open Matrix
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [DecidableEq α]

inductive Table where
  | yes | no

open Table

def bias : Table → ℚ
  | yes => 0
  | no => 1/4

def weight : Table → Bool → ℚ
  | yes,false => 121/130
  | yes,true => 9/130
  | no,false => 7/100
  | no,true => -7/100

noncomputable def quadruple (e : ι) (P : Op α) : Table → Op (Register ι × α)
  | yes => (1/4:ℝ) • ((branch e (plus P) (4/5) (3/5)+branch e (plus P) (4/5) (-(3/5)))+
          (branch e (plus P) (12/13) (5/13)+branch e (plus P) (12/13) (-(5/13))))
  | no => (1/4:ℝ) • ((branch e (plus P) (7/25) (24/25)+branch e (plus P) (7/25) (-(24/25)))+
          (branch e (plus (-P)) 0 1+branch e (plus (-P)) 0 (-1)))

noncomputable def compressed (P : Op α) (t : Table) (u : Bool) :=
    (bias t:ℝ) • (1:Op α)+(weight t u:ℝ) • plus P

theorem branch_blocks (e : ι) (P : Op α) (t : Table) :
    quadruple e P t=direct (fun b : Register ι => compressed P t (b e)) := by
  cases t <;> rw [quadruple,sign_pair,sign_pair,combine_direct] <;>
    congr 1 <;> funext b <;> ext i j <;> cases b e <;>
    simp [compressed,bias,weight,radius,plus] <;> ring

theorem weight_pos (t : Table) : 0<(weight t false:ℝ) := by cases t <;> norm_num [weight]

theorem weight_le (t : Table) (u : Bool) : (weight t u:ℝ)≤(weight t false:ℝ) := by
  cases t <;> cases u <;> norm_num [weight]

variable [Fintype α] {P : Op α}

theorem compressed_symmetric (h : Binary P) (t : Table) (u : Bool) :
    (compressed P t u)ᵀ=compressed P t u := by
  rw [compressed,transpose_add,transpose_smul,transpose_smul,transpose_one,h.symmetric]

theorem compressed_mono (h : Binary P) (t : Table) (u : Bool) (x : α → ℝ) :
    x ⬝ᵥ compressed P t u *ᵥ x≤x ⬝ᵥ compressed P t false *ᵥ x := by
  simp only [compressed,add_mulVec,smul_mulVec,dotProduct_add,dotProduct_smul,smul_eq_mul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right (weight_le t u) (h.positive x))
#print axioms branch_blocks
#print axioms weight_pos
#print axioms weight_le
#print axioms compressed_symmetric
#print axioms compressed_mono
end StageTest

namespace StageTest
open Finset

open Matrix Table
variable {ι α : Type} [Fintype ι] [DecidableEq ι] [Fintype α] [DecidableEq α] {n : ℕ}

noncomputable def assembly (P : ι → Op α) (t : Table) :=
    average (fun e => quadruple e (P e) t)

noncomputable def convertScore (t : Table) (r : ℝ) := (bias t:ℝ)+(weight t false:ℝ)*r

theorem assembled_top {P : ι → Op α} {r : ℝ} (hi : 0<Fintype.card ι)
    (hp : ∀ e,Binary (P e)) (h : TopValue (average fun e => plus (P e)) r) (t : Table) :
    TopValue (assembly P t) (convertScore t r) := by
  let F (e : ι) (b : Register ι) := compressed (P e) t (b e)
  have eq : assembly P t=direct (fun b => average (fun i => F i b)) := by
    rw [assembly,←average_direct F]
    exact congrArg average (funext fun e => branch_blocks e (P e) t)
  rw [eq]
  apply direct_top (fun _ => false)
  · change TopValue (average (fun e => (bias t:ℝ) • (1:Op α)+(weight t false:ℝ) • plus (P e))) _
    rw [constant_add hi]
    exact h.affine _ _ (weight_pos t).le
  · intro b
    exact average_symmetric fun e => compressed_symmetric (hp e) _ _
  intro b x
  exact average_mono (fun e v => compressed_mono (hp e) t (b e) v) x

noncomputable def score (n : ℕ) (t : Table) := convertScore t (optimum n)

noncomputable def literalTest (n : ℕ) (t : Table) := assembly (@reading n) t

theorem literal_top (h : 0<n) (t : Table) :
    TopValue (literalTest n t) (score n t) :=
  assembled_top (by rw [edge_card];omega) read_binary (data_top h) t

theorem optimum_range (h : 0<n) : 3/4≤optimum n ∧ optimum n≤1 := by
  have he := height_window n
  have hp : (0:ℝ)<4*n := by positivity
  unfold optimum
  have h1 : 1/4 ≤ (height (n+1)-1)/(4*n) := by rw [le_div_iff₀ hp];linarith
  have h2 : (height (n+1)-1)/(4*n)≤1/2 := by rw [div_le_iff₀ hp];linarith
  constructor <;> linarith

theorem promise (h : 0<n) :
    2/3 < (363:ℝ)/520 ∧ 363/520≤score n yes ∧ score n no≤8/25 ∧ (8:ℝ)/25<1/3 := by
  have he := optimum_range h
  norm_num [score,convertScore,weight,bias]
  constructor <;> linarith
#print axioms assembled_top
#print axioms literal_top
#print axioms optimum_range
#print axioms promise
end StageTest

namespace StageTest
open Finset

open Matrix Table
variable {n : ℕ} {α : Type} [Fintype α] [DecidableEq α] {r : ℝ} {A : Op α}

omit [DecidableEq α] in
theorem TopValue.unique (h : TopValue A r) {s : ℝ} (e : TopValue A s) : r=s := by
  have h0 {Y : Op α} {a b : ℝ} (ha : TopValue Y a) (hb : TopValue Y b) : a≤b := by
    obtain ⟨x,hx,he⟩ := ha.attain
    have hp := lt_of_le_of_ne (QubitExchange.dot_pos x) (Ne.symm (mt dotProduct_self_eq_zero.mp hx))
    have hh := hb.bound x
    rw [he,dotProduct_smul,smul_eq_mul] at hh
    exact le_of_mul_le_mul_right hh hp
  exact le_antisymm (h0 h e) (h0 e h)

def constantPart (n : ℕ) (t : Table) : ℚ :=
   bias t+weight t false*(1/2-1/(4*n))

def variablePart (n : ℕ) (t : Table) : ℚ :=
   weight t false/(4*n)

theorem score_affine (n : ℕ) (t : Table) :
    score n t=(constantPart n t:ℝ)+(variablePart n t:ℝ)*height (n+1) := by
  unfold score convertScore constantPart variablePart optimum
  push_cast
  ring

theorem varying (h : 0<n) (t : Table) : variablePart n t≠0 := by
  have hp : 0<weight t false := by exact_mod_cast weight_pos t
  unfold variablePart
  positivity

theorem score_degree (h : 0<n) (k : ℕ) (e : n+1=2^(k+1)) (t : Table) :
    IsIntegral ℚ (score n t) ∧ (minpoly ℚ (score n t)).natDegree=n+1 := by
  obtain ⟨hi,hp⟩ := height_degree k
  rw [score_affine,e]
  have hh := affine_degree _ hi (constantPart n t) _ (varying h t)
  exact ⟨hh.1,hh.2.trans hp⟩

theorem rejection_degree (h : 0<n) (k : ℕ) (e : n+1=2^(k+1)) (t : Table) :
    (minpoly ℚ (1-score n t)).natDegree=n+1 := by
  obtain ⟨hi,hp⟩ := score_degree h k e t
  have hd := (affine_degree _ hi 1 (-1) (by norm_num)).2.trans hp
  simpa [sub_eq_add_neg] using hd

theorem matrix_size (h : 0<n) (k : ℕ) (e : n+1=2^(k+1)) (t : Table)
    (v : ℝ) (hv : TopValue (literalTest n t) v) (M : Matrix α α ℚ) {x : α → ℝ}
    (hx : x≠0) (he : M.map (algebraMap ℚ ℝ) *ᵥ x=(1-v) • x) : n+1 ≤ Fintype.card α := by
  have hd := rational_eigen M _ hx he
  rwa [hv.unique (literal_top h t),rejection_degree h k e t] at hd
#print axioms TopValue.unique
#print axioms score_affine
#print axioms varying
#print axioms score_degree
#print axioms rejection_degree
#print axioms matrix_size
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
variable {α : Type} [Fintype α]

noncomputable def cx (A : Op α) := A.map Complex.ofReal
noncomputable def reVec (x : α → ℂ) := fun i => (x i).re
noncomputable def imVec (x : α → ℂ) := fun i => (x i).im
noncomputable def mass (x : α → ℂ) := (star x ⬝ᵥ x).re

theorem split_inner (v w : α → ℂ) :
    (star v ⬝ᵥ w).re = reVec v ⬝ᵥ reVec w+imVec v ⬝ᵥ imVec w := by
  simp [dotProduct,reVec,imVec,Complex.re_sum,sum_add_distrib]

theorem split_state (A : Op α) (v : α → ℂ) :
    energy (cx A) v=(reVec v ⬝ᵥ A *ᵥ reVec v)+(imVec v ⬝ᵥ A *ᵥ imVec v) := by
  have h : reVec (cx A *ᵥ v)=A *ᵥ reVec v ∧ imVec (cx A *ᵥ v)=A *ᵥ imVec v := by
    constructor <;> funext x <;> simp [cx,reVec,imVec,mulVec,dotProduct,Complex.re_sum,Complex.im_sum]
  rw [energy,split_inner,h.1,h.2]

theorem mass_pos {x : α → ℂ} (hx : x≠0) : 0<mass x := by
  have e : reVec x≠0 ∨ imVec x≠0 := by
    by_contra! h
    apply hx
    funext i
    apply Complex.ext
    · exact congrFun h.1 i
    exact congrFun h.2 i
  rw [mass,split_inner]
  rcases e with h|h
  · exact add_pos_of_pos_of_nonneg
      (lt_of_le_of_ne (dot_pos _) (Ne.symm (mt dotProduct_self_eq_zero.mp h))) (dot_pos _)
  exact add_pos_of_nonneg_of_pos (dot_pos _)
    (lt_of_le_of_ne (dot_pos _) (Ne.symm (mt dotProduct_self_eq_zero.mp h)))

theorem complex_top {A : Op α} {r : ℝ} (h : TopValue A r) :
    IsGreatest {c : ℝ | ∃ x : α → ℂ, x≠0 ∧ energy (cx A) x/mass x=c} r := by
  constructor
  · obtain ⟨y,hy,he⟩ := h.attain
    let x := fun i => (y i:ℂ)
    have h0 : x≠0 := by
      intro e
      apply hy
      funext i
      simpa [x] using congrFun e i
    refine ⟨x,h0,(div_eq_iff (mass_pos h0).ne').mpr ?_⟩
    have h1 : reVec x=y := by ext i;simp [x,reVec]
    have h2 : imVec x=0 := by ext i;simp [x,imVec]
    rw [split_state,mass,split_inner,h1,h2,he,dotProduct_smul,smul_eq_mul]
    simp
  rintro c ⟨x,hx,rfl⟩
  rw [div_le_iff₀ (mass_pos hx),split_state,mass,split_inner,mul_add]
  exact add_le_add (h.bound _) (h.bound _)
#print axioms split_inner
#print axioms split_state
#print axioms mass_pos
#print axioms complex_top
end StageTest

namespace StageTest
open Finset

open Matrix Table QubitExchange

abbrev SystemSpace (n : ℕ) := Register (Edge n) × Data n

noncomputable def possible (n : ℕ) (t : Table) : Set ℝ :=
    {r | ∃ x : SystemSpace n → ℂ,x≠0 ∧ 1-energy (cx (literalTest n t)) x/mass x=r}

theorem actual_minimum {n : ℕ} (h : 0<n) (t : Table) : IsLeast (possible n t) (1-score n t) := by
  obtain ⟨⟨x,hx,he⟩,hb⟩ := complex_top (literal_top h t)
  refine ⟨⟨x,hx,by rw [he]⟩,?_⟩
  rintro r ⟨y,hy,rfl⟩
  exact sub_le_sub_left (hb ⟨y,hy,rfl⟩) _

theorem both_promises {n : ℕ} (h : 0<n) :
    (∃ r,IsLeast (possible n yes) r ∧ r<1/3) ∧
    (∃ r,IsLeast (possible n no) r ∧ 2/3<r) := by
  obtain ⟨a,b,c,d⟩ := promise h
  exact ⟨⟨_,actual_minimum h yes,by linarith⟩,⟨_,actual_minimum h no,by linarith⟩⟩

theorem exact_test {n k : ℕ} (h : 0<n) (e : n+1=2^(k+1))
    (t : Table) {r : ℝ} (hr : IsLeast (possible n t) r) :
    (minpoly ℚ r).natDegree=n+1 ∧
    ∀ d : ℕ,∀ M : Matrix (Fin d) (Fin d) ℚ,∀ x : Fin d → ℝ,x≠0 →
      (M.map (algebraMap ℚ ℝ)) *ᵥ x=r • x → n+1≤d := by
  have hd : (minpoly ℚ r).natDegree=n+1 := by
    rw [hr.unique (actual_minimum h t),rejection_degree h k e]
  refine ⟨hd,?_⟩
  intro d M x hx he
  have hh := rational_eigen _ _ hx he
  rwa [hd,Fintype.card_fin] at hh

theorem family (d : ℕ) :
    ∃ n : ℕ,(∃ r,IsLeast (possible n yes) r ∧ r<1/3) ∧
    (∃ r,IsLeast (possible n no) r ∧ 2/3<r) ∧
    ∀ t : Table,∀ r : ℝ,IsLeast (possible n t) r → d<(minpoly ℚ r).natDegree := by
  let n := 2^(d+1)-1
  have h : d+1<2^(d+1) := Nat.lt_two_pow_self
  have hp : 0<n := by dsimp [n];omega
  have he : n+1=2^(d+1) := by dsimp [n];omega
  refine ⟨n,(both_promises hp).1,(both_promises hp).2,?_⟩
  intro t r hr
  rw [(exact_test hp he t hr).1]
  omega
#print axioms actual_minimum
#print axioms both_promises
#print axioms exact_test
#print axioms family
end StageTest

namespace StageTest
open Finset

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
variable {α β : Type} [Fintype α]
abbrev CMat (α : Type) := Matrix α α ℂ

noncomputable def discard (X : CMat (α × β)) : CMat β :=
    ∑ a : α,X.submatrix (fun i => (a,i)) (fun i => (a,i))

theorem discard_apply (X : CMat (α × β)) (i j : β) :
    discard X i j=∑ a,X (a,i) (a,j) := by
  simp [discard,Matrix.sum_apply]

theorem discard_add (X Y : CMat (α × β)) : discard (X+Y)=discard X+discard Y := by
  ext i j
  simp [discard_apply,sum_add_distrib]

theorem discard_sub (X Y : CMat (α × β)) : discard (X-Y)=discard X-discard Y := by
  ext i j
  simp [discard_apply,sum_sub_distrib]

theorem discard_sum {ι : Type} [Fintype ι] (X : ι → CMat (α × β)) :
    discard (∑ i,X i)=∑ i,discard (X i) := by
  ext i j
  simp only [discard_apply,Matrix.sum_apply]
  rw [sum_comm]

theorem discard_positive {X : CMat (α × β)} (h : X.PosSemidef) :
    (discard X).PosSemidef := by
  rw [←Matrix.nonneg_iff_posSemidef]
  exact sum_nonneg (fun a _ => (h.submatrix (fun i => (a,i))).nonneg)

theorem discard_tensor (L : CMat α) (B : CMat β) :
    discard (L ⊗ₖ B)=L.trace • B := by
  ext i j
  simp [discard_apply,trace,←sum_mul]

variable [Fintype β] [DecidableEq β]

noncomputable def applyPart (L : CMat α) (X : CMat (α × β)) :=
    discard ((L ⊗ₖ (1:CMat β))ᴴ*X*(L ⊗ₖ (1:CMat β)))

theorem apply_tensor (L P : CMat α) (B : CMat β) (hL : L.IsHermitian) :
    applyPart L (P ⊗ₖ B)=(L*L*P).trace • B := by
  rw [applyPart,conjTranspose_kronecker,hL.eq,conjTranspose_one,←mul_kronecker_mul,
    ←mul_kronecker_mul,one_mul,mul_one,discard_tensor,trace_mul_comm (L*P),←mul_assoc]

theorem apply_mono (L : CMat α) {X Y : CMat (α × β)} (h : X≤Y) :
    applyPart L X ≤ applyPart L Y := by
  rw [Matrix.le_iff,applyPart,applyPart,←discard_sub,←sub_mul,←mul_sub]
  exact discard_positive (Matrix.le_iff.mp h |>.conjTranspose_mul_mul_same _)
#print axioms discard_apply
#print axioms discard_add
#print axioms discard_sub
#print axioms discard_sum
#print axioms discard_positive
#print axioms discard_tensor
#print axioms apply_tensor
#print axioms apply_mono
end StageTest

namespace StageTest
open Finset

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
variable {α : Type} [Fintype α] [DecidableEq α] {P Q : CMat α}

structure Direction (P : CMat α) : Prop where
  herm : P.IsHermitian
  square : P*P=1
  zero : P.trace=0

theorem Direction.opposite (h : Direction P) : Direction (-P) := by
  exact ⟨h.herm.neg,by rw [neg_mul_neg,h.square],by rw [trace_neg,h.zero,neg_zero]⟩

theorem Direction.repeat (h : Direction P) : (1+P)*(1+P)=(1+P)+(1+P) := by
  rw [add_mul,one_mul,mul_add,mul_one,h.square,add_comm P]

theorem Direction.h (h : Direction P) : (1+P).IsHermitian := isHermitian_one.add h.herm

theorem Direction.nn (h : Direction P) : (1+P).PosSemidef := by
  have e := posSemidef_conjTranspose_mul_self (1+P)
  rw [h.h.eq,h.repeat,←two_smul ℝ] at e
  have h0 := e.smul (by norm_num : (0:ℝ)≤1/2)
  norm_num [smul_smul] at h0
  exact h0

theorem Direction.base_trace (h : Direction P) :
    ((1+P)*(1+P)*1).trace=2*(Fintype.card α:ℂ) := by
  rw [mul_one,h.repeat,trace_add,trace_add,h.zero,add_zero,trace_one,two_mul]

theorem Direction.cross_trace (h : Direction P) (hc : Q.trace=0) :
    ((1+P)*(1+P)*Q).trace=2*(P*Q).trace := by
  rw [h.repeat,add_mul,trace_add,add_mul,one_mul,trace_add,hc,zero_add,two_mul]

omit [Fintype α] [DecidableEq α] in
theorem clear_scale {s : ℝ} (hs : 0<s) (h : (s:ℂ) • P ≤ (s:ℂ) • Q) : P≤Q := by
  rw [Matrix.le_iff,←smul_sub] at h
  have e := h.smul (inv_nonneg.mpr hs.le)
  have hh : (s:ℂ) • (Q-P)=s • (Q-P) := IsScalarTower.algebraMap_smul ℂ s _
  rw [hh,inv_smul_smul₀ hs.ne'] at e
  exact Matrix.le_iff.mpr e
#print axioms Direction.opposite
#print axioms Direction.repeat
#print axioms Direction.h
#print axioms Direction.nn
#print axioms Direction.base_trace
#print axioms Direction.cross_trace
#print axioms clear_scale
end StageTest

namespace StageTest
open Finset

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] {P : ι → CMat α} {Q : CMat α} {D : ι → CMat β} {B C : CMat β}

structure Directions (P : ι → CMat α) : Prop where
  good : ∀ i,Direction (P i)
  orth : ∀ i j,i≠j → (P i*P j).trace=0

noncomputable def expand (P : ι → CMat α) (B : CMat β) (D : ι → CMat β) :=
     (1:CMat α) ⊗ₖ B+∑ i,P i ⊗ₖ D i

omit [DecidableEq α] in
theorem apply_linear (L : CMat α) (X : CMat (α × β)) (Y : ι → CMat (α × β)) :
    applyPart L (X+∑ i,Y i)=applyPart L X+∑ i,applyPart L (Y i) := by
  simp only [applyPart,mul_add,mul_sum,add_mul,sum_mul,discard_add,discard_sum]

theorem apply_expansion (h : Directions P) (hq : Direction Q) (B : CMat β) (D : ι → CMat β) :
    applyPart (1+Q) (expand P B D)=
     (2*(Fintype.card α:ℂ)) • B+∑ j,(2*(Q*P j).trace) • D j := by
  rw [expand,apply_linear,apply_tensor _ _ _ hq.h,hq.base_trace]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [apply_tensor _ _ _ hq.h,hq.cross_trace (h.good j).zero]

variable [Nonempty α]

theorem extract (h : Directions P) (hq : Direction Q)
    (i : ι) (s : ℂ) (ho : ∀ j,i≠j → (Q*P j).trace=0)
    (hd : (Q*P i).trace=(Fintype.card α:ℂ)*s)
    (hc : expand P B D ≤ (1:CMat α) ⊗ₖ C) :
    B+s • D i≤C := by
  have he := apply_mono (1+Q) hc
  rw [apply_expansion h hq,apply_tensor _ _ _ hq.h,hq.base_trace,
    sum_eq_single i _ (by simp),hd,←mul_assoc,mul_smul _ s,←smul_add] at he
  · apply clear_scale (by positivity : 0<(2:ℝ)*Fintype.card α)
    push_cast
    exact he
  intro j _ hj
  rw [ho j (Ne.symm hj),mul_zero,zero_smul]

theorem menu_necessary (h : Directions P) (hc : expand P B D≤(1:CMat α) ⊗ₖ C)
    (i : ι) : B+D i≤C ∧ B-D i≤C := by
  have hi := h.good i
  have ha := extract h hi i 1 (h.orth i) (by rw [hi.square,trace_one,mul_one]) hc
  have hb := extract h hi.opposite i (-1)
    (fun j hj => by rw [neg_mul,trace_neg,h.orth i j hj,neg_zero])
    (by rw [neg_mul,hi.square,trace_neg,trace_one,mul_neg_one]) hc
  simpa only [one_smul,neg_one_smul,sub_eq_add_neg] using And.intro ha hb
#print axioms apply_linear
#print axioms apply_expansion
#print axioms extract
#print axioms menu_necessary
end StageTest

namespace StageTest
open Finset

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker
variable {α β ι : Type} [DecidableEq α] {P : CMat α} {Y Z B C : CMat β}

theorem tensor_lift (ha : (1+P).PosSemidef) (hb : (1+ -P).PosSemidef)
    (hc : (Y+Z).PosSemidef) (hd : (Y-Z).PosSemidef) :
    ((1:CMat α) ⊗ₖ Y+P ⊗ₖ Z).PosSemidef := by
  have hh := (ha.kronecker hc).add (hb.kronecker hd)
  have e : (1+P) ⊗ₖ (Y+Z)+(1+ -P) ⊗ₖ (Y-Z)=(2:ℝ) • ((1:CMat α) ⊗ₖ Y+P ⊗ₖ Z) := by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [two_smul,Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,kronecker_apply]
    ring
  rw [e] at hh
  have h0 := hh.smul (by norm_num : (0:ℝ)≤1/2)
  norm_num [smul_smul] at h0
  exact h0

variable [Fintype α]

theorem tensor_upper (hp : Direction P) (h : B+Z≤C) (l : B-Z≤C) :
    (1:CMat α) ⊗ₖ B+P ⊗ₖ Z≤(1:CMat α) ⊗ₖ C := by
  have hh : (C-B+-Z).PosSemidef := by
    rw [show C-B+-Z=C-(B+Z) by abel]
    exact Matrix.le_iff.mp h
  have hl : (C-B- -Z).PosSemidef := by
    rw [show C-B- -Z=C-(B-Z) by abel]
    exact Matrix.le_iff.mp l
  have he := tensor_lift hp.nn hp.opposite.nn hh hl
  rw [Matrix.le_iff,show (1:CMat α) ⊗ₖ C-((1:CMat α) ⊗ₖ B+P ⊗ₖ Z)=
      (1:CMat α) ⊗ₖ (C-B)+P ⊗ₖ (-Z) by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp only [Matrix.add_apply,Matrix.neg_apply,Matrix.sub_apply,kronecker_apply]
    ring]
  exact he

variable [Fintype ι]

omit [Fintype α] in
theorem tensor_baseline {S : ι → CMat α} {W D : ι → CMat β}
    (ha : ∀ i,(1+S i).PosSemidef) (hb : ∀ i,(1+ -S i).PosSemidef)
    (hc : ∀ i,(W i+D i).PosSemidef) (hd : ∀ i,(W i-D i).PosSemidef)
    (he : (B-∑ i,W i).PosSemidef) :
    (∑ i,S i ⊗ₖ D i) ≤ (1:CMat α) ⊗ₖ B := by
  have hp (i : ι) : S i ⊗ₖ D i ≤ (1:CMat α) ⊗ₖ W i := by
    have ht := tensor_lift (hb i) (by rw [neg_neg];exact ha i) (hc i) (hd i)
    rw [Matrix.le_iff,show (1:CMat α) ⊗ₖ W i-S i ⊗ₖ D i=
        (1:CMat α) ⊗ₖ W i+(-S i) ⊗ₖ D i by
      ext ⟨a,b⟩ ⟨c,d⟩
      simp [sub_eq_add_neg]]
    exact ht
  refine (sum_le_sum (fun i _ => hp i)).trans ?_
  rw [Matrix.le_iff,show (1:CMat α) ⊗ₖ B-∑ i,(1:CMat α) ⊗ₖ W i=
      (1:CMat α) ⊗ₖ (B-∑ i,W i) by
    ext ⟨a,b⟩ ⟨c,d⟩
    simp [Matrix.sum_apply,mul_sum,mul_sub]]
  exact PosSemidef.one.kronecker he
#print axioms tensor_lift
#print axioms tensor_upper
#print axioms tensor_baseline
end StageTest

namespace StageTest
open Finset

open Matrix
open scoped MatrixOrder ComplexOrder Kronecker

theorem balance_sum {G : Type} [AddCommGroup G] [PartialOrder G] [IsOrderedAddMonoid G]
    {X T U : G} {t : ℕ} (ht : 0<t) (h : T≤X) (e : t • X+T≤t • U) :
    (t+1) • (X+T)≤(2*t) • U := by
  cases t with
  | zero => omega
  | succ t =>
    have hm : t • T≤t • X := nsmul_le_nsmul_right h t
    have h0 := add_le_add_left hm (t • X+(X+T)+(X+T))
    calc
      _ ≤ 2 • ((t+1) • X+T) := by
        rw [two_nsmul]
        simp only [add_nsmul,one_nsmul,nsmul_add]
        convert h0 using 1 <;> abel
      _ ≤ (2:ℕ) • ((t+1) • U) := nsmul_le_nsmul_right e 2
      _ = _ := by rw [mul_smul]

variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype ι] {P : ι → CMat α}
    {D : ι → CMat β} {B C : CMat β}

def menuCap (B : CMat β) (D : ι → CMat β) (C : CMat β) :=
  ∀ i,B+D i≤C ∧ B-D i≤C

theorem menu_upper (h : Directions P) (ht : 0<Fintype.card ι)
    (hc : menuCap B D C) (hb : (∑ i,P i ⊗ₖ D i)≤(1:CMat α) ⊗ₖ B) :
    (Fintype.card ι+1) • expand P B D ≤
      (2*Fintype.card ι) • ((1:CMat α) ⊗ₖ C) := by
  have he := sum_le_card_nsmul univ (fun i => (1:CMat α) ⊗ₖ B+P i ⊗ₖ D i)
    ((1:CMat α) ⊗ₖ C) (fun i _ => tensor_upper (h.good i) (hc i).1 (hc i).2)
  rw [sum_add_distrib,sum_const,card_univ] at he
  exact balance_sum ht hb he

theorem menu_sandwich [Nonempty α] [Fintype β] [DecidableEq β]
    (h : Directions P) (ht : 0<Fintype.card ι) (hb : (∑ i,P i ⊗ₖ D i)≤(1:CMat α) ⊗ₖ B) :
    (expand P B D≤(1:CMat α) ⊗ₖ C → menuCap B D C) ∧
    (menuCap B D C → (Fintype.card ι+1) • expand P B D ≤
      (2*Fintype.card ι) • ((1:CMat α) ⊗ₖ C)) :=
  ⟨fun hc => menu_necessary h hc,fun hc => menu_upper h ht hc hb⟩
#print axioms balance_sum
#print axioms menu_upper
#print axioms menu_sandwich
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
open scoped MatrixOrder ComplexOrder Kronecker
variable {α β ι : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    [Fintype ι] {P : ι → CMat α} {B : CMat β} {D : ι → CMat β}

omit [DecidableEq α] in
theorem energy_monotone {X Y : CMat α} (h : X≤Y) (x : α → ℂ) : energy X x≤energy Y x := by
  have he := (Complex.nonneg_iff.mp ((Matrix.le_iff.mp h).dotProduct_mulVec_nonneg x)).1
  rw [sub_mulVec,dotProduct_sub,Complex.sub_re,sub_nonneg] at he
  exact he

omit [DecidableEq α] in
theorem energy_multiple (m : ℕ) (X : CMat α) (x : α → ℂ) :
    energy (m • X) x=(m:ℝ)*energy X x := by
  rw [←Nat.cast_smul_eq_nsmul ℝ,energy,smul_mulVec,dotProduct_smul,Complex.smul_re,
    smul_eq_mul]
  rfl

theorem cap_energy (x : α → ℂ) (u : ℝ) :
    energy (u • (1:CMat α)) x=u*mass x := by
  rw [energy,smul_mulVec,one_mulVec,dotProduct_smul,Complex.smul_re,smul_eq_mul,mass]

theorem menu_gain (h : Directions P) (ht : 0<Fintype.card ι)
    (hb : (∑ i,P i ⊗ₖ D i)≤(1:CMat α) ⊗ₖ B) (x : α × β → ℂ) (hx : mass x=1)
    (u : ℝ) (hc : menuCap B D (u • (1:CMat β))) :
    ((Fintype.card ι:ℝ)+1)*energy (expand P B D) x≤2*Fintype.card ι*u := by
  have he := energy_monotone (menu_upper h ht hc hb) x
  rw [kronecker_smul,one_kronecker_one,energy_multiple,energy_multiple,cap_energy,hx,mul_one] at he
  push_cast at he
  exact he

theorem decision_yes (h : Directions P) (ht : 0<Fintype.card ι)
    (hb : (∑ i,P i ⊗ₖ D i)≤(1:CMat α) ⊗ₖ B)
    (x : α × β → ℂ) (hx : mass x=1) (ha : 2/3≤energy (expand P B D) x)
    (u : ℝ) (hu : u < 1/3 + 1/(3*(Fintype.card ι:ℝ))) :
    ¬menuCap B D (u • (1:CMat β)) := by
  intro hc
  have hp : (0:ℝ)<Fintype.card ι := by positivity
  have hq : (u-1/3)*(3*(Fintype.card ι:ℝ)) < 1 := by
    rw [←lt_div_iff₀ (by positivity)]
    linarith
  linarith only [menu_gain h ht hb x hx u hc,hq,
    mul_le_mul_of_nonneg_left ha (by positivity : 0≤(Fintype.card ι:ℝ)+1)]

theorem decision_no [Nonempty α] (h : Directions P)
    (hc : expand P B D≤(1/3:ℝ) • (1:CMat (α × β))) :
    menuCap B D ((1/3:ℝ) • (1:CMat β)) := by
  apply menu_necessary h
  rw [kronecker_smul,one_kronecker_one]
  exact hc
#print axioms energy_monotone
#print axioms energy_multiple
#print axioms cap_energy
#print axioms menu_gain
#print axioms decision_yes
#print axioms decision_no
end StageTest

namespace StageTest
open Finset

open Matrix
variable {N : ℕ}

def mirror (x : Word N) := fun i : Fin N => x i.rev

theorem mirror_mirror (x : Word N) : mirror (mirror x)=x := by
  funext i
  simp [mirror]

def reversal (N : ℕ) : Word N ≃ Word N :=
    ⟨mirror,mirror,mirror_mirror,mirror_mirror⟩

noncomputable def reflected (A : Op (Word N)) : Op (Word N) :=
    A.submatrix mirror mirror

noncomputable def reversed (x : Word N → ℝ) := x ∘ mirror

theorem reflected_act (A : Op (Word N)) (x : Word N → ℝ) (i : Word N) :
    (reflected A *ᵥ x) i=(A *ᵥ reversed x) (mirror i) := by
  change (∑ j,A (mirror i) (mirror j)*x j)=∑ k,A (mirror i) k*x (mirror k)
  rw [←Equiv.sum_comp (reversal N) (fun k => A (mirror i) k*x (mirror k))]
  simp [reversal,mirror_mirror]

theorem mirror_top {A : Op (Word N)} {r : ℝ} (h : TopValue A r) :
    TopValue (reflected A) r := by
  constructor
  · rw [reflected,transpose_submatrix,h.symm]
  · intro x
    have e := h.bound (reversed x)
    have he (f : Word N → ℝ) :
        reversed x ⬝ᵥ f = x ⬝ᵥ reversed f := by
      change (∑ i,x (mirror i)*f i)=∑ i,x i*f (mirror i)
      rw [←Equiv.sum_comp (reversal N) (fun i => x (mirror i)*f i)]
      simp [reversal,mirror_mirror]
    have e1 : reversed (reversed x)=x := by ext i;simp [reversed,mirror_mirror]
    have e2 : reversed (A *ᵥ reversed x)=reflected A *ᵥ x := by
      funext i
      exact (reflected_act A x i).symm
    rwa [he,he,e1,e2] at e
  obtain ⟨x,hx,he⟩ := h.attain
  have e : reversed (reversed x)=x := by ext i;simp [reversed,mirror_mirror]
  refine ⟨reversed x,?_,?_⟩
  · intro hz
    exact hx (by rw [←e,hz];rfl)
  funext i
  rw [reflected_act,e,he]
  rfl
#print axioms mirror_mirror
#print axioms reflected_act
#print axioms mirror_top
end StageTest

namespace StageTest
open Finset

open Matrix
variable {N : ℕ}

theorem mirror_bit (x : Word N) (j : ℕ) (hj : j<N) :
    readBit (mirror x) j=readBit x (N-1-j) := by
  have h : N-1-j<N := by omega
  simp only [readBit,dite_eq_left hj,dite_eq_left h,mirror]
  have e : (⟨j,hj⟩ : Fin N).rev=⟨N-1-j,h⟩ := by apply Fin.ext;simp [Fin.rev];omega
  exact congrArg (fun a : Fin N => if x a then (-1:ℝ) else 1) e

theorem mirror_toggle (x : Word N) (j : ℕ) (hj : j<N) :
    mirror (toggle j (mirror x))=toggle (N-1-j) x := by
  funext i
  have e : N-(i.val+1)=j ↔ i.val=N-1-j := by omega
  simp [mirror,toggle,e]

theorem other_probe (v : Word N → ℝ) (x : Word N) (j : ℕ) (hj : j+1<N) :
    (reflected (probe N j) *ᵥ v) x=
      readBit x ((N-1-(j+1))+1)*v (toggle (N-1-(j+1)) x) := by
  rw [reflected_act,probe_action,mirror_bit x j (by omega),reversed,Function.comp_apply,
    mirror_toggle x (j+1) hj,show N-1-(j+1)+1=N-1-j by omega]

theorem flip_toggle (x : Word N) (j k : ℕ) : flip j (toggle k x)=toggle k (flip j x) := by
  funext i
  by_cases e : i.val=k
  · subst k
    by_cases h : i.val≤j <;> simp [toggle,flip,h]
  simp [toggle,flip,e]

theorem toggle_bit (x : Word N) (j i : ℕ) (hi : i<N) :
    readBit (toggle j x) i=(if i=j then (-1:ℝ) else 1)*readBit x i := by
  by_cases h : i=j
  · subst j
    cases e : x ⟨i,hi⟩ <;> simp [readBit,toggle,hi,e]
  simp [readBit,toggle,hi,h]

theorem toggle_sign (x : Word N) (j k : ℕ) (hk : k≤N) :
    parity (toggle j x) k=(if j<k then (-1:ℝ) else 1)*parity x k := by
  induction k with
  | zero => simp [parity]
  | succ k ih =>
    rw [parity_step,toggle_bit _ _ _ hk,ih (by omega),parity_step]
    split_ifs <;> first | omega | ring

theorem other_commute (j k : ℕ) (hj : j<N) (hk : k+1<N) :
    stringOp N j*reflected (probe N k)=reflected (probe N k)*stringOp N j := by
  apply Matrix.ext_of_mulVec_single
  intro i
  funext x
  rw [←mulVec_mulVec,←mulVec_mulVec,string_action,other_probe _ _ _ hk,other_probe _ _ _ hk,
    string_action,flip_toggle,toggle_sign _ _ _ hj.le,read_flip _ _ _ (by omega)]
  simp only [Nat.lt_iff_add_one_le]
  ring
#print axioms mirror_bit
#print axioms mirror_toggle
#print axioms other_probe
#print axioms flip_toggle
#print axioms toggle_bit
#print axioms toggle_sign
#print axioms other_commute
end StageTest

namespace StageTest
open Finset

open Matrix
variable {n : ℕ}

theorem reflected_path (n : ℕ) :
    reflected (pathSum n)=∑ e : Edge n,reflected (reading e) := by
  rw [←sum_reading]
  ext i j
  simp [reflected,Matrix.sum_apply]

theorem commute_string (j : ℕ) (h : j<2*n+1) :
    Commute (stringOp (2*n+1) j) (reflected (pathSum n)) := by
  rw [reflected_path]
  apply Commute.sum_right
  rintro ⟨i,_|_⟩ _
  · exact other_commute j (2*i.val) h (by omega)
  exact other_commute j (2*i.val+1) h (by omega)

theorem commute_left (v : Fin (n+1) → ℝ) :
    Commute (mix evenOp v) (reflected (pathSum n)) := by
  apply Commute.sum_left
  intro i _
  rw [evenOp]
  exact ((commute_string _ (by omega)).smul_left _).smul_left _

theorem commute_right (v : Fin n → ℝ) :
    Commute (mix oddOp v) (reflected (pathSum n)) := by
  apply Commute.sum_left
  intro i _
  rw [oddOp]
  exact ((commute_string _ (by omega)).smul_left _).smul_left _

theorem commute_mode (k : Fin (n+1)) : Commute (mode k) (reflected (pathSum n)) :=
  (commute_left _).mul_left (commute_right _)

theorem commute_invert (k : Fin (n+1)) : Commute (invert k) (reflected (pathSum n)) :=
  commute_left _
#print axioms reflected_path
#print axioms commute_string
#print axioms commute_left
#print axioms commute_right
#print axioms commute_mode
#print axioms commute_invert
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α ι : Type} [Fintype α] [DecidableEq α]

theorem attain_inside [DecidableEq ι] (F G : ι → Op α) (t : ι → ℝ)
    (hs : ∀ i,F i*F i=t i^2 • (1:Op α)) (hi : ∀ i,G i*G i=1)
    (ha : ∀ i,skewly (G i) (F i)) (hp : ∀ i j,i≠j → F i*F j=F j*F i)
    (hm : ∀ i j,i≠j → G i*F j=F j*G i)
    (M : Op α) (r : ℝ) (h0 : ∃ v : α → ℝ,v≠0 ∧ M *ᵥ v=r • v)
    (hf : ∀ i,Commute (F i) M) (hg : ∀ i,Commute (G i) M) (s : Finset ι) :
    ∃ x : α → ℝ,x≠0 ∧ M *ᵥ x=r • x ∧ ∀ i∈s,F i *ᵥ x=t i • x := by
  induction s using Finset.induction_on with
  | empty => obtain ⟨v,hv,he⟩ := h0; exact ⟨v,hv,he,by simp⟩
  | @insert j s hj ih =>
    obtain ⟨x,hx,hr,he⟩ := ih
    by_cases hz : F j *ᵥ x+t j • x=0
    · refine ⟨G j *ᵥ x,nonzero_move (hi _) hx,move_operator (hg j).symm.eq hr,?_⟩
      intro i h
      rcases mem_insert.mp h with rfl|h
      · exact reverse_value (ha _) (eq_neg_of_add_eq_zero_left hz)
      exact move_operator (hm j i (by rintro rfl; contradiction)).symm (he i h)
    refine ⟨_,hz,?_,?_⟩
    · rw [mulVec_add,move_operator (hf j).symm.eq hr,mulVec_smul,hr,smul_add,smul_comm (t j) r]
    intro i h
    rcases mem_insert.mp h with e|h
    · subst i
      exact raise_value (hs _) _
    rw [mulVec_add,move_operator (hp i j (by rintro rfl; contradiction)) (he i h),
      mulVec_smul,he i h,smul_add,smul_comm (t j) (t i)]

theorem joint_high (n : ℕ) :
    ∃ v : Data n → ℝ,v≠0 ∧ reflected (pathSum n) *ᵥ v=(height (n+1)-1) • v ∧
      pathSum n *ᵥ v=(height (n+1)-1) • v := by
  obtain ⟨v,hv,hr,he⟩ := attain_inside mode invert sigma mode_sq invert_sq invert_same
    mode_commute invert_commute _ _ (mirror_top (path_formula n)).attain
    commute_mode commute_invert univ
  refine ⟨v,hv,hr,?_⟩
  rw [←mode_sum,sum_mulVec,←exact_total (by omega : 0<n+1),sum_smul]
  exact sum_congr rfl he

noncomputable def crossed (n : ℕ) := (1/2:ℝ) • (pathSum n+reflected (pathSum n))

theorem crossed_top (n : ℕ) : TopValue (crossed n) (height (n+1)-1) := by
  have h := path_formula n
  have k := mirror_top h
  constructor
  · rw [crossed,transpose_smul,transpose_add,h.symm,k.symm]
  · intro v
    rw [crossed,smul_mulVec,add_mulVec,dotProduct_smul,smul_eq_mul,dotProduct_add]
    linarith [h.bound v,k.bound v]
  obtain ⟨v,hv,hr,he⟩ := joint_high n
  refine ⟨v,hv,?_⟩
  rw [crossed,smul_mulVec,add_mulVec,he,hr,←two_smul ℝ,smul_smul]
  norm_num
#print axioms attain_inside
#print axioms joint_high
#print axioms crossed_top
end StageTest

namespace StageTest
open Finset

open Matrix Complex
open scoped ComplexConjugate
variable {N : ℕ}

noncomputable def localChange (j : ℕ) (x y : Bool) : ℂ :=
    if j%2=0 then (if y then (if x then I else -I) else 1)
    else if x=y then 1 else I

theorem columns_change (j : ℕ) (x y : Bool) :
    ∑ z : Bool,conj (localChange j z x)*localChange j z y=
      if x=y then 2 else 0 := by
  rw [Fintype.sum_bool]
  by_cases h : j%2=0 <;> cases x <;> cases y <;> simp [localChange,h,I_mul_I] <;> ring

noncomputable def changeAll (N : ℕ) : CMat (Word N) :=
    Matrix.of fun x y => ∏ i : Fin N,localChange i.val (x i) (y i)

theorem product_gram (N : ℕ) :
    (changeAll N)ᴴ*changeAll N=((2:ℂ)^N) • (1:CMat (Word N)) := by
  ext x y
  have h := Fintype.prod_sum (κ:=fun _ : Fin N => Bool)
    (fun i z => conj (localChange i.val z (x i))*localChange i.val z (y i))
  simp only [columns_change,Fintype.prod_ite_zero,prod_const,card_univ,Fintype.card_fin] at h
  simp only [Matrix.mul_apply,conjTranspose_apply,changeAll,of_apply,star_def,map_prod,
    ←prod_mul_distrib,Matrix.smul_apply,Matrix.one_apply,smul_eq_mul,mul_ite,mul_one,mul_zero]
  rw [←h]
  simp only [←funext_iff]

noncomputable def changeBasis (N : ℕ) : CMat (Word N) :=
    ((Real.sqrt 2)⁻¹:ℝ)^N • changeAll N

theorem rotation_unitary (N : ℕ) : (changeBasis N)ᴴ*changeBasis N=1 := by
  rw [changeBasis,conjTranspose_smul,star_trivial,smul_mul_assoc,mul_smul_comm,product_gram,
    smul_smul,←mul_pow,←mul_inv,Real.mul_self_sqrt (by norm_num : (0:ℝ)≤2)]
  have e : ((2:ℝ)⁻¹)^N • ((2:ℂ)^N) = 1 := by
    rw [Complex.real_smul]
    push_cast
    rw [inv_pow,inv_mul_cancel₀ (pow_ne_zero _ (two_ne_zero' ℂ))]
  rw [←smul_assoc,e,one_smul]

theorem rotation_onto (N : ℕ) : changeBasis N*(changeBasis N)ᴴ=1 :=
    (Matrix.mul_eq_one_comm_of_equiv (Equiv.refl _)).mp (rotation_unitary _)
#print axioms columns_change
#print axioms product_gram
#print axioms rotation_unitary
#print axioms rotation_onto
end StageTest

namespace StageTest
open Finset

open Matrix Complex
variable {N : ℕ}

noncomputable def pol (x : Bool) : ℂ := if x then -1 else 1

theorem two_columns (j : ℕ) (a b x y : Bool) :
    2*(if a=b then (0:ℂ) else localChange j (!a) x * localChange (j+1) (!b) y)=
      pol x*(localChange j a x*localChange (j+1) b (!y))+
      pol y*(localChange j a (!x)*localChange (j+1) b y) := by
  by_cases h : j%2=0
  · have e : (j+1)%2≠0 := by omega
    cases a <;> cases b <;> cases x <;> cases y <;>
      simp [pol,localChange,h,e,I_mul_I] <;> ring
  have e : (j+1)%2=0 := by omega
  cases a <;> cases b <;> cases x <;> cases y <;>
      simp [pol,localChange,h,e,I_mul_I] <;> ring

noncomputable def rest (i j : Fin N) (x y : Word N) :=
    ∏ s∈(univ.erase i).erase j,localChange s.val (x s) (y s)

theorem split_gate (i j : Fin N) (h : i≠j) (x y : Word N) :
    changeAll N x y=
     (localChange i.val (x i) (y i)*localChange j.val (x j) (y j))*rest i j x y := by
  rw [changeAll,of_apply,←mul_prod_erase _ _ (mem_univ i),
    ←mul_prod_erase _ _ (show j∈univ.erase i by simp [h.symm]),←mul_assoc,rest]

theorem rest_right (i j : Fin N) (x y : Word N) :
    rest i j x (toggle j.val y)=rest i j x y ∧
      rest i j x (toggle i.val y)=rest i j x y := by
  have hs (s : Fin N) (h : s∈(univ.erase i).erase j) : s.val≠i.val ∧ s.val≠j.val := by
    simp only [mem_erase,mem_univ,and_true] at h
    exact ⟨fun e => h.2 (Fin.ext e),fun e => h.1 (Fin.ext e)⟩
  constructor <;> apply prod_congr rfl <;> intro s h
  · simp [toggle,(hs _ h).2]
  simp [toggle,(hs _ h).1]

theorem rest_left (i j : Fin N) (x y : Word N) :
    rest i j (toggle i.val (toggle j.val x)) y=rest i j x y := by
  apply prod_congr rfl
  intro s h
  simp only [mem_erase,mem_univ,and_true] at h
  simp [toggle,show s.val≠i.val from fun e => h.2 (Fin.ext e),
    show s.val≠j.val from fun e => h.1 (Fin.ext e)]
#print axioms two_columns
#print axioms split_gate
#print axioms rest_right
#print axioms rest_left
end StageTest

namespace StageTest
open Finset

open Matrix
variable {N : ℕ}

noncomputable def letter (i j : Fin N) : Op (Word N) :=
    Matrix.of fun x y => if toggle j.val x=y then readBit x i.val else 0

noncomputable def hop (i j : Fin N) : Op (Word N) :=
    Matrix.of fun x y => if x i=x j then 0 else
       if toggle i.val (toggle j.val x)=y then 1 else 0

theorem letter_on (i j : Fin N) (v : Word N → ℝ) (x : Word N) :
    (letter i j *ᵥ v) x = readBit x i.val * v (toggle j.val x) := by
  simp [letter,mulVec,dotProduct,ite_mul]

theorem toggle_twice (j : ℕ) (x : Word N) : toggle j (toggle j x)=x := by
  funext i
  by_cases h : i.val=j <;> simp [toggle,h]

theorem toggle_equal (j : ℕ) (x y : Word N) : toggle j x=y ↔ x=toggle j y :=
  ⟨fun e => by rw [←e,toggle_twice],fun e => by rw [e,toggle_twice]⟩

theorem letter_column (i j : Fin N) (h : i≠j) (x y : Word N) :
    (changeAll N*cx (letter i j)) x y=pol (y i)*changeAll N x (toggle j.val y) := by
  have e : i.val≠j.val := fun z => h (Fin.ext z)
  rw [Matrix.mul_apply]
  simp only [cx,letter,Matrix.map_apply,of_apply,toggle_equal j.val _ y,apply_ite,
    Complex.ofReal_zero,mul_zero,sum_ite_eq',mem_univ,ite_true]
  rw [toggle_bit y j.val i.val i.isLt,ite_eq_right e,one_mul,mul_comm]
  cases hy : y i <;> simp [pol,readBit,hy]

theorem hop_row (i j : Fin N) (x y : Word N) :
    (cx (hop i j)*changeAll N) x y=
      if x i=x j then 0 else changeAll N (toggle i.val (toggle j.val x)) y := by
  rw [Matrix.mul_apply]
  by_cases e : x i=x j <;> simp [hop,cx,e,apply_ite]

theorem hop_change (i j : Fin N) (he : j.val=i.val+1) :
    (2:ℂ) • (cx (hop i j)*changeAll N) = changeAll N*(cx (letter i j)+cx (letter j i)) := by
  have e : i≠j := by intro h;subst j;omega
  have en : i.val≠j.val := by omega
  rw [mul_add]
  ext x y
  rw [Matrix.smul_apply,smul_eq_mul,hop_row,Matrix.add_apply,letter_column i j e,
    letter_column j i e.symm]
  simp only [split_gate i j e,rest_left,(rest_right i j x y).1,(rest_right i j x y).2]
  simp only [toggle,ite_true,ite_eq_right en,ite_eq_right (Ne.symm en)]
  have ht := congrArg (fun a : ℂ => a*rest i j x y)
    (two_columns i.val (x i) (x j) (y i) (y j))
  rw [←he] at ht
  by_cases h : x i=x j
  · rw [ite_eq_left h] at ht ⊢
    linear_combination ht
  rw [ite_eq_right h] at ht ⊢
  linear_combination ht
#print axioms letter_on
#print axioms toggle_twice
#print axioms toggle_equal
#print axioms letter_column
#print axioms hop_row
#print axioms hop_change
end StageTest

namespace StageTest
open Finset

open Matrix
variable {n : ℕ}

theorem group_steps {α : Type} [AddCommMonoid α] (f : ℕ → α) (n : ℕ) :
    (∑ i∈range (2*n),f i)=∑ j∈range n,(f (2*j)+f (2*j+1)) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.mul_succ,sum_range_succ,sum_range_succ,ih,sum_range_succ,add_assoc]

theorem forward_letters (n : ℕ) :
    (∑ j : Fin (2*n),letter j.castSucc j.succ)=pathSum n := by
  change (∑ j : Fin (2*n),probe (2*n+1) j.val)=_
  rw [Fin.sum_univ_eq_sum_range (probe (2*n+1)),group_steps]
  exact (Fin.sum_univ_eq_sum_range (fun j => probe (2*n+1) (2*j)+probe (2*n+1) (2*j+1)) n).symm

theorem reflected_letter (j : Fin n) :
    reflected (letter j.castSucc j.succ)=letter j.rev.succ j.rev.castSucc := by
  change reflected (probe (n+1) j.val)=_
  apply Matrix.ext_of_mulVec_single
  intro i
  funext x
  rw [other_probe _ _ _ (by omega : j.val+1<n+1),letter_on,Fin.val_succ,Fin.val_castSucc]
  have h : n+1-1-(j.val+1)=j.rev.val := by simp [Fin.rev]
  rw [h]

theorem backward_letters (n : ℕ) :
    (∑ j : Fin (2*n),letter j.succ j.castSucc)=reflected (pathSum n) := by
  rw [←forward_letters]
  have h := Equiv.sum_comp (Fin.revPerm (n:=2*n)) (fun j => letter j.succ j.castSucc)
  rw [←h]
  change (∑ j : Fin (2*n),letter j.rev.succ j.rev.castSucc)=_
  simp_rw [←reflected_letter]
  ext i j
  simp [reflected,Matrix.sum_apply]

noncomputable def hopping (n : ℕ) : Op (Data n) :=
    ∑ j : Fin (2*n),hop j.castSucc j.succ
#print axioms group_steps
#print axioms forward_letters
#print axioms reflected_letter
#print axioms backward_letters
end StageTest

namespace StageTest
open Finset

open Matrix
variable {α ι : Type} [Fintype ι]

theorem cast_add (A B : Op α) : cx (A+B)=cx A+cx B := by
  ext i j
  simp [cx]

theorem cast_coeff (r : ℝ) (A : Op α) : cx (r • A)=(r:ℂ) • cx A := by
  ext i j
  simp [cx]

theorem cast_sum (A : ι → Op α) : cx (∑ k,A k)=∑ k,cx (A k) := by
  ext i j
  simp [cx,Matrix.sum_apply]

theorem hopping_sum (n : ℕ) :
    (2:ℂ) • (cx (hopping n)*changeAll (2*n+1))=
      changeAll (2*n+1)*cx (pathSum n+reflected (pathSum n)) := by
  have hh (j : Fin (2*n)) :=
    hop_change j.castSucc j.succ (by simp)
  rw [hopping,cast_sum,sum_mul,Finset.smul_sum]
  simp_rw [hh]
  rw [←mul_sum,sum_add_distrib,←cast_sum,←cast_sum,forward_letters,backward_letters,cast_add]

theorem hopping_rotate (n : ℕ) :
    cx (hopping n)*changeBasis (2*n+1)=changeBasis (2*n+1)*cx (crossed n) := by
  rw [changeBasis,mul_smul_comm,smul_mul_assoc,crossed,cast_coeff,
    mul_smul_comm,←hopping_sum,smul_smul (↑(1/2:ℝ):ℂ)]
  norm_num
#print axioms cast_add
#print axioms cast_coeff
#print axioms cast_sum
#print axioms hopping_sum
#print axioms hopping_rotate
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
open scoped MatrixOrder ComplexOrder Kronecker
variable {α : Type} [Fintype α] [DecidableEq α] {A : Op α} {r : ℝ}

structure SharpCap (F : CMat α) (r : ℝ) : Prop where
  lower : F.PosSemidef
  upper : F≤r • (1:CMat α)
  attain : ∃ x : α → ℂ,x≠0 ∧ F *ᵥ x=r • x

omit [Fintype α] [DecidableEq α] in
theorem herm_cx (h : Aᵀ=A) : (cx A).IsHermitian := by
  rw [IsHermitian]
  ext i j
  have e : A j i=A i j := congrFun (congrFun h i) j
  simp [cx,e]

omit [DecidableEq α] in
theorem positive_cx (h : Aᵀ=A) (hh : ∀ x : α → ℝ,0≤x ⬝ᵥ A *ᵥ x) :
    (cx A).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg (herm_cx h)
  intro x
  rw [Complex.nonneg_iff]
  refine ⟨?_,((herm_cx h).im_star_dotProduct_mulVec_self x).symm⟩
  change 0≤energy (cx A) x
  rw [split_state]
  exact add_nonneg (hh _) (hh _)

omit [Fintype α] in
theorem cast_one : cx (1:Op α)=(1:CMat α) :=
    Matrix.map_one _ Complex.ofReal_zero Complex.ofReal_one

omit [Fintype α] [DecidableEq α] in
theorem scale_cx (r : ℝ) (A : Op α) : cx (r • A)=r • cx A := by
  rw [cast_coeff]
  exact IsScalarTower.algebraMap_smul ℂ r _

theorem cap_of_real (h : TopValue A r) (hh : ∀ x : α → ℝ,0≤x ⬝ᵥ A *ᵥ x) :
    SharpCap (cx A) r := by
  refine ⟨positive_cx h.symm hh,?_,?_⟩
  · have e : r • (1:CMat α)-cx A=cx (r • (1:Op α)-A) := by
      rw [←cast_one,←scale_cx]
      ext i j
      simp [cx]
    rw [Matrix.le_iff,e]
    apply positive_cx (by rw [transpose_sub,transpose_smul,transpose_one,h.symm])
    intro x
    rw [sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,smul_eq_mul,
      sub_nonneg]
    exact h.bound x
  obtain ⟨x,hx,he⟩ := h.attain
  refine ⟨fun i => (x i:ℂ),?_,?_⟩
  · intro e
    apply hx
    funext i
    simpa using congrFun e i
  funext i
  simpa [mulVec,dotProduct,cx,Complex.ofReal_sum,Complex.real_smul]
    using congrArg Complex.ofReal (congrFun he i)
#print axioms herm_cx
#print axioms positive_cx
#print axioms cast_one
#print axioms scale_cx
#print axioms cap_of_real
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
open scoped MatrixOrder ComplexOrder Kronecker
variable {α : Type} [Fintype α] [DecidableEq α] {X Y U : CMat α} {r : ℝ}

theorem SharpCap.rotate (h : SharpCap X r) (hr : Uᴴ*U=1) (hl : U*Uᴴ=1) (he : Y*U=U*X) :
    SharpCap Y r := by
  have hy : U*X*Uᴴ=Y := by rw [←he,mul_assoc,hl,mul_one]
  refine ⟨hy ▸ h.lower.mul_mul_conjTranspose_same U,?_,?_⟩
  · have hu := (Matrix.le_iff.mp h.upper).mul_mul_conjTranspose_same U
    rwa [mul_sub,sub_mul,hy,mul_smul_comm,mul_one,smul_mul_assoc,hl,←Matrix.le_iff] at hu
  obtain ⟨x,hx,hv⟩ := h.attain
  refine ⟨U *ᵥ x,?_,?_⟩
  · intro hz
    exact hx (by rw [←one_mulVec x,←hr,←mulVec_mulVec,hz,mulVec_zero])
  rw [mulVec_mulVec,he,←mulVec_mulVec,hv,mulVec_smul]

theorem SharpCap.optimal (h : SharpCap X r) :
    IsGreatest {c : ℝ | ∃ x : α → ℂ,x≠0 ∧ energy X x/mass x=c} r := by
  constructor
  · obtain ⟨v,hv,he⟩ := h.attain
    refine ⟨v,hv,?_⟩
    rw [energy,he,dotProduct_smul,Complex.smul_re,smul_eq_mul,div_eq_iff (mass_pos hv).ne',mass]
  rintro c ⟨x,hx,rfl⟩
  rw [div_le_iff₀ (mass_pos hx),←cap_energy]
  exact energy_monotone h.upper x

theorem SharpCap.double (h : SharpCap X r) (hr : 0≤r) :
    SharpCap (X ⊗ₖ X) (r^2) := by
  refine ⟨h.lower.kronecker h.lower,?_,?_⟩
  · have hu := Matrix.le_iff.mp h.upper
    have hp : (r • (1:CMat α)).PosSemidef := PosSemidef.one.smul hr
    have hh := (hu.kronecker h.lower |>.add (hp.kronecker hu))
    have e : (r • (1:CMat α)-X) ⊗ₖ X+(r • (1:CMat α)) ⊗ₖ (r • (1:CMat α)-X)=
        (r^2) • (1:CMat (α × α))-X ⊗ₖ X := by
      rw [←one_kronecker_one]
      ext ⟨i,j⟩ ⟨a,b⟩
      simp only [Matrix.add_apply,Matrix.sub_apply,kronecker_apply,Matrix.smul_apply,Complex.real_smul,
        Complex.ofReal_pow]
      ring
    exact Matrix.le_iff.mpr (e ▸ hh)
  obtain ⟨x,hx,he⟩ := h.attain
  refine ⟨fun p => x p.1*x p.2,?_,?_⟩
  · obtain ⟨i,hi⟩ := Function.ne_iff.mp hx
    intro hz
    exact mul_ne_zero hi hi (congrFun hz (i,i))
  funext ⟨i,j⟩
  change (∑ p : α × α,(X ⊗ₖ X) (i,j) p*(x p.1*x p.2))=_
  rw [Fintype.sum_prod_type]
  have e : (X *ᵥ x) i*(X *ᵥ x) j=r^2 • (x i*x j) := by
    rw [he,Pi.smul_apply,Pi.smul_apply,Complex.real_smul,Complex.real_smul,Complex.real_smul,
      Complex.ofReal_pow]
    ring
  change _=r^2 • (x i*x j)
  rw [←e]
  simp only [mulVec,dotProduct,sum_mul,mul_sum,kronecker_apply]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  apply sum_congr rfl
  intro b _
  ring
#print axioms SharpCap.rotate
#print axioms SharpCap.optimal
#print axioms SharpCap.double
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
open scoped Kronecker
variable {n : ℕ}

noncomputable def standard (n : ℕ) (P : Op (Data n)) :=
    (1/2:ℝ) • (1:Op (Data n))+(1/(4*(n:ℝ))) • P

theorem forward_nonneg (h : 0<n) (x : Data n → ℝ) :
    0≤x ⬝ᵥ standard n (pathSum n) *ᵥ x := by
  rw [standard,←average_reading h,average,smul_mulVec,dotProduct_smul,smul_eq_mul,sum_mulVec,
    dotProduct_sum]
  exact mul_nonneg (by positivity) (sum_nonneg fun e _ => (read_binary e).positive x)

theorem backward_nonneg (h : 0<n) (x : Data n → ℝ) :
    0≤x ⬝ᵥ standard n (reflected (pathSum n)) *ᵥ x := by
  have he := forward_nonneg h (reversed x)
  have h1 : reversed x ⬝ᵥ reversed x=x ⬝ᵥ x :=
    Equiv.sum_comp (reversal (2*n+1)) (fun i => x i*x i)
  have h2 : reversed x ⬝ᵥ pathSum n *ᵥ reversed x=x ⬝ᵥ reflected (pathSum n) *ᵥ x := by
    have e := Equiv.sum_comp (reversal (2*n+1)) (fun i => x i*(reflected (pathSum n) *ᵥ x) i)
    simp only [reversal,Equiv.coe_fn_mk,reflected_act,mirror_mirror] at e
    simp only [dotProduct,reflected_act]
    exact e
  simp only [standard,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul] at he ⊢
  rwa [h1,h2] at he

theorem crossed_nonneg (h : 0<n) (x : Data n → ℝ) :
    0≤x ⬝ᵥ standard n (crossed n) *ᵥ x := by
  have he := forward_nonneg h x
  have hr := backward_nonneg h x
  simp only [standard,crossed,add_mulVec,smul_mulVec,one_mulVec,dotProduct_add,dotProduct_smul,
    smul_eq_mul] at he hr ⊢
  linarith

noncomputable def unitHops (n : ℕ) := cx (standard n (hopping n))

theorem one_copy (h : 0<n) : SharpCap (unitHops n) (optimum n) := by
  have ht : TopValue (standard n (crossed n)) (optimum n) := by
    rw [optimum,div_eq_inv_mul (height (n+1)-1),←one_div]
    exact (crossed_top n).affine _ _ (by positivity)
  apply (cap_of_real ht (crossed_nonneg h)).rotate (rotation_unitary _) (rotation_onto _)
  simp only [unitHops,standard,cast_add,scale_cx,cast_one,add_mul,mul_add,smul_mul_assoc,
    mul_smul_comm,one_mul,mul_one,hopping_rotate]

theorem two_copy (h : 0<n) :
    SharpCap (unitHops n ⊗ₖ unitHops n) ((optimum n)^2) :=
  (one_copy h).double (by linarith [(optimum_range h).1])
#print axioms forward_nonneg
#print axioms backward_nonneg
#print axioms crossed_nonneg
#print axioms one_copy
#print axioms two_copy
end StageTest

namespace StageTest
open Finset

open Polynomial IntermediateField

theorem product_divides {p q f : ℚ[X]} (hp : Irreducible p) (hq : Irreducible q)
    (mp : p.Monic) (mq : q.Monic) (h : p≠q) (a : p∣f) (b : q∣f) : p*q∣f := by
  obtain ⟨s,hs⟩ := a
  rw [hs] at b
  rcases hq.prime.dvd_or_dvd b with e|e
  · exact (h (eq_of_monic_of_associated mq mp
      ((hq.dvd_irreducible_iff_associated hp).mp e)).symm).elim
  rw [hs]
  exact mul_dvd_mul_left p e

theorem degree_square_le {x : ℝ} (h : IsIntegral ℚ x) :
    (minpoly ℚ (x^2)).natDegree≤(minpoly ℚ x).natDegree := by
  let _ := adjoin.finiteDimensional h
  have e : ℚ⟮x^2⟯ ≤ ℚ⟮x⟯ := adjoin_simple_le_iff.mpr (pow_mem (mem_adjoin_simple_self _ _) _)
  rw [←adjoin.finrank (h.pow 2),←adjoin.finrank h]
  exact LinearMap.finrank_le_finrank_of_injective (f:=(inclusion e).toLinearMap) (inclusion_injective e)

theorem degree_square {x : ℝ} (h : IsIntegral ℚ x) (he : minpoly ℚ x≠minpoly ℚ (-x)) :
    (minpoly ℚ (x^2)).natDegree=(minpoly ℚ x).natDegree := by
  apply le_antisymm (degree_square_le h)
  let g : ℚ[X] := (minpoly ℚ (x^2)).comp (X^2)
  have hm : g.Monic := (minpoly.monic (h.pow 2)).comp (monic_X_pow 2) (by simp)
  have ha : minpoly ℚ x ∣ g := by
    apply minpoly.dvd
    unfold g
    rw [aeval_comp,map_pow,aeval_X,minpoly.aeval]
  have hb : minpoly ℚ (-x) ∣ g := by
    apply minpoly.dvd
    unfold g
    rw [aeval_comp,map_pow,aeval_X,neg_sq,minpoly.aeval]
  have hd := natDegree_le_of_dvd (product_divides (minpoly.irreducible h)
    (minpoly.irreducible h.neg) (minpoly.monic h) (minpoly.monic h.neg) he ha hb) hm.ne_zero
  have eq := (affine_degree x h 0 (-1) (by norm_num)).2
  norm_num at eq
  unfold g at hd
  rw [natDegree_mul (minpoly.ne_zero h) (minpoly.ne_zero h.neg),eq,natDegree_comp,natDegree_X_pow] at hd
  omega
#print axioms product_divides
#print axioms degree_square_le
#print axioms degree_square
end StageTest

namespace StageTest
open Finset

open Matrix Polynomial QubitExchange
open scoped MatrixOrder ComplexOrder
variable {α : Type} [Fintype α] [DecidableEq α] {r : ℝ}

noncomputable def complexRat (M : Matrix α α ℚ) := M.map (algebraMap ℚ ℂ)

theorem rational_characteristic (M : Matrix α α ℚ) (r : ℝ) :
    aeval r M.charpoly=0 ↔ ∃ x : α → ℂ,x≠0 ∧ complexRat M *ᵥ x=r • x := by
  have e : aeval r M.charpoly=0 ↔ aeval (algebraMap ℝ ℂ r) M.charpoly=0 := by
    rw [aeval_algebraMap_apply]
    exact (map_eq_zero_iff _ (algebraMap ℝ ℂ).injective).symm
  rw [e,aeval_def,eval₂_eq_eval_map,←charpoly_map,eval_charpoly,
    ←exists_mulVec_eq_zero_iff]
  have hv (x : α → ℂ) : scalar α (algebraMap ℝ ℂ r) *ᵥ x = r • x := by
    ext i
    simp [scalar_apply,Complex.real_smul]
  simp only [sub_mulVec,hv,sub_eq_zero,complexRat,eq_comm]

theorem positive_distinct (M : Matrix α α ℚ) (h : SharpCap (complexRat M) r) (hp : 0<r) :
    minpoly ℚ r≠minpoly ℚ (-r) := by
  intro he
  have hd := minpoly.dvd ℚ _ ((rational_characteristic M r).mpr h.attain)
  rw [he] at hd
  have h0 : aeval (-r) M.charpoly=0 := by
    obtain ⟨q,hq⟩ := hd
    rw [hq,map_mul,minpoly.aeval,zero_mul]
  obtain ⟨x,hx,ha⟩ := (rational_characteristic M (-r)).mp h0
  have hv := (Complex.nonneg_iff.mp (h.lower.dotProduct_mulVec_nonneg x)).1
  rw [ha,dotProduct_smul,Complex.smul_re,smul_eq_mul,neg_mul] at hv
  exact (not_le_of_gt (mul_pos hp (mass_pos hx))) (neg_nonneg.mp hv)
#print axioms rational_characteristic
#print axioms positive_distinct
end StageTest

namespace StageTest
open Finset

open Matrix QubitExchange
open scoped Kronecker
variable {N n : ℕ}

def ratJump (i j : Fin N) : Matrix (Word N) (Word N) ℚ :=
    Matrix.of fun x y => if x i=x j then 0 else
       if toggle i.val (toggle j.val x)=y then 1 else 0

def ratHops (n : ℕ) : Matrix (Data n) (Data n) ℚ :=
    (1/2:ℚ) • (1:Matrix (Data n) (Data n) ℚ)+(1/(4*(n:ℚ))) •
      (∑ i : Fin (2*n),ratJump i.castSucc i.succ)

theorem cast_hops (n : ℕ) : complexRat (ratHops n)=unitHops n := by
  ext x y
  simp [complexRat,ratHops,unitHops,standard,hopping,Matrix.sum_apply,cx,ratJump,hop,
    Complex.ofReal_sum,Matrix.one_apply,apply_ite]

theorem data_degree {k : ℕ} (h : 0<n) (e : n+1=2^(k+1)) :
    IsIntegral ℚ (optimum n) ∧ (minpoly ℚ (optimum n)).natDegree=n+1 := by
  have eq : optimum n=(((1/2-1/(4*(n:ℚ)):ℚ)):ℝ)+((1/(4*(n:ℚ)):ℚ):ℝ)*height (n+1) := by
    unfold optimum
    push_cast
    ring
  obtain ⟨hi,hp⟩ := height_degree k
  rw [eq,e]
  have ha := affine_degree _ hi (1/2-1/(4*(n:ℚ))) (1/(4*(n:ℚ))) (by positivity)
  exact ⟨ha.1,ha.2.trans hp⟩

theorem hop_degree {k : ℕ} (h : 0<n) (e : n+1=2^(k+1)) :
    (minpoly ℚ (optimum n^2)).natDegree=n+1 := by
  obtain ⟨hi,hp⟩ := data_degree h e
  have he := positive_distinct (ratHops n) (r:=optimum n)
    (by rw [cast_hops];exact one_copy h) (by linarith [(optimum_range h).1])
  exact (degree_square hi he).trans hp

theorem hop_answer {k : ℕ} (h : 0<n) (e : n+1=2^(k+1)) :
    IsLeast {v : ℝ | ∃ x : Data n × Data n → ℂ,x≠0 ∧
       1-energy (unitHops n ⊗ₖ unitHops n) x/mass x=v} (1-(optimum n)^2)
      ∧ (minpoly ℚ (1-(optimum n)^2)).natDegree=n+1 := by
  obtain ⟨⟨x,hx,he⟩,hb⟩ := (two_copy h).optimal
  refine ⟨⟨⟨x,hx,by rw [he]⟩,?_⟩,?_⟩
  · rintro v ⟨y,hy,rfl⟩
    exact sub_le_sub_left (hb ⟨y,hy,rfl⟩) _
  have h0 := (affine_degree _ ((data_degree h e).1.pow 2) 1 (-1) (by norm_num)).2
  simpa [sub_eq_add_neg] using h0.trans (hop_degree h e)
#print axioms cast_hops
#print axioms data_degree
#print axioms hop_degree
#print axioms hop_answer
end StageTest

namespace StageTest
open Finset

open Real

theorem path_margin {n : ℕ} (hn : 0<n) : 1/2+1/π < optimum n := by
  let t := angle (n+1)
  have ht : 0<t := by unfold t angle; positivity
  have hs : 2*((n:ℝ)+1)*t=π/2 := by
    simpa using scaled_angle (by omega : 0<n+1)
  have hn1 : (1:ℝ)≤n := by exact_mod_cast hn
  have ht1 : t<2/5 := by
    nlinarith [mul_le_mul_of_nonneg_right hn1 ht.le,Real.pi_lt_d2]
  have ht2 : 1+t/2<4/π := by
    rw [lt_div_iff₀ Real.pi_pos]
    nlinarith [mul_lt_mul_of_pos_right ht1 Real.pi_pos,Real.pi_lt_d2]
  have he : (4/π*(n+1:ℝ))*t=1 := by
    have hπ := Real.pi_pos
    field_simp
    linarith
  have h3 : (1+4/π*n)*sin t<cos t := by
    calc
      _ ≤ (1+4/π*n)*t := mul_le_mul_of_nonneg_left (sin_le ht.le) (by positivity)
      _ < 1-t^2/2 := by linarith only [he,mul_lt_mul_of_pos_right ht2 ht]
      _ ≤ cos t := Real.one_sub_sq_div_two_le_cos
  have hx : 1+4/π*n < height (n+1) := by
    rw [height,lt_div_iff₀ (sin_angle (by omega))]
    exact h3
  rw [optimum,add_lt_add_iff_left,lt_div_iff₀ (by positivity)]
  rw [show 1/π*(4*(n:ℝ))=4/π*n by ring]
  linarith

theorem hop_yes {n : ℕ} (hn : 0<n) : 2/3<(optimum n)^2 := by
  have hp : (20:ℝ)/63<1/π := by
    rw [lt_div_iff₀ Real.pi_pos]
    linarith [Real.pi_lt_d2]
  nlinarith [path_margin hn]
#print axioms path_margin
#print axioms hop_yes
end StageTest

