import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Inverse
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Real.Pi.Bounds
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
import Mathlib.Tactic.FunProp
namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]

noncomputable def qform (C : Matrix ι ι ℝ) (x : ι → ℝ) := x ⬝ᵥ C *ᵥ x

def cell (p : ι → β) (b : β) := univ.filter (fun i => p i=b)

noncomputable def cost (p : ι → β) (x : ι → ℝ) (b : β) :=
    ∑ i∈cell p b,(x i)^2

def Full (p : ι → β) (x : ι → ℝ) := (∀ i,0≤x i) ∧ ∀ b,cost p x b=1

structure Prices (w : β → ℝ) : Prop where
  nn : ∀ i,0≤w i
  total : ∑ i,w i=1

noncomputable def bill (p : ι → β) (x : ι → ℝ) (w : β → ℝ) := ∑ b,w b*cost p x b

def Secures (p : ι → β) (C : Matrix ι ι ℝ) (w : β → ℝ) (μ : ℝ) :=
    ∀ x,μ*qform C x≤bill p x w

omit [Fintype β] in
theorem in_cell {p : ι → β} {i : ι} {b : β} : i∈cell p b ↔ p i=b := by
  simp [cell]

theorem collect_bill (p : ι → β) (x : ι → ℝ) (w : β → ℝ) :
    bill p x w=∑ i,w (p i)*(x i)^2 := by
  simp only [bill,cost,mul_sum,cell,sum_filter]
  rw [sum_comm]
  simp

theorem Full.payment {p : ι → β} {x : ι → ℝ} (h : Full p x) (w : β → ℝ) :
    bill p x w=∑ b,w b := by simp only [bill,h.2,mul_one]

omit [Fintype β] in
theorem Full.bounds {p : ι → β} {x : ι → ℝ} (h : Full p x) (i : ι) : x i≤1 := by
  have e : (x i)^2 ≤ cost p x (p i) :=
    single_le_sum (f:=fun j => (x j)^2) (fun _ _ => sq_nonneg _) (in_cell.mpr rfl)
  rw [h.2] at e
  nlinarith
#print axioms in_cell
#print axioms collect_bill
#print axioms Full.payment
#print axioms Full.bounds
end ClockPrices


namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [DecidableEq β] {p : ι → β} {x : ι → ℝ}

theorem cells_nonempty (hp : Function.Surjective p) (b : β) :
    (cell p b).Nonempty := by
  obtain ⟨i,hi⟩ := hp b
  exact ⟨i,in_cell.mpr hi⟩

theorem Full.singleton (h : Full p x) (j : ι) (hs : ∀ k,p k=p j → k=j) : x j=1 := by
  have e := h.2 (p j)
  rw [cost,sum_eq_single j] at e
  · nlinarith [h.1 j]
  · intro i hi hn
    exact (hn (hs _ (in_cell.mp hi))).elim
  · exact fun hi => (hi (in_cell.mpr rfl)).elim

noncomputable def length (p : ι → β) (g : ι → ℝ) (b : β) :=
    Real.sqrt (cost p g b)

noncomputable def normalize (p : ι → β) (g : ι → ℝ) (i : ι) :=
    g i / length p g (p i)

theorem positive_cost (hp : Function.Surjective p) (h : ∀ i,0<x i) (b : β) :
    0<cost p x b := sum_pos (fun i _ => sq_pos_of_pos (h i)) (cells_nonempty hp b)

theorem positive_length (hp : Function.Surjective p) (h : ∀ i,0<x i) (b : β) :
    0<length p x b := Real.sqrt_pos_of_pos (positive_cost hp h b)

theorem normalize_full (hp : Function.Surjective p) (h : ∀ i,0<x i) : Full p (normalize p x) := by
  refine ⟨fun i => (div_pos (h i) (positive_length hp h _)).le,?_⟩
  intro b
  have he (i : ι) (hi : i∈cell p b) :
      (normalize p x i)^2=(x i)^2/length p x b^2 := by
    rw [normalize,in_cell.mp hi,div_pow]
  rw [cost,sum_congr rfl he,←sum_div,length,Real.sq_sqrt (positive_cost hp h b).le]
  exact div_self (positive_cost hp h b).ne'

theorem compact_spheres (p : ι → β) : IsCompact {x | Full p x} := by
  have he : {x | Full p x}=Set.Icc (0:ι → ℝ) 1 ∩ (⋂ b : β,{x | cost p x b=1}) := by
    ext x
    simp only [Set.mem_ofPred_eq,Set.mem_inter_iff,Set.mem_Icc,Set.mem_iInter]
    exact ⟨fun h => ⟨⟨h.1,h.bounds⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩
  rw [he]
  refine isCompact_Icc.inter_right (isClosed_iInter fun b => isClosed_eq ?_ continuous_const)
  unfold cost
  fun_prop

theorem exists_peak (hp : Function.Surjective p) (C : Matrix ι ι ℝ) :
    ∃ h,Full p h ∧ ∀ y,Full p y → qform C y≤qform C h := by
  have hn : {x | Full p x}.Nonempty := ⟨_,normalize_full hp (x:=fun _ => 1) (by simp)⟩
  have hc : Continuous (qform C) := by
    unfold qform mulVec dotProduct
    fun_prop
  obtain ⟨h,hf,hm⟩ := (compact_spheres p).exists_isMaxOn hn hc.continuousOn
  exact ⟨h,hf,fun y hy => hm hy⟩
#print axioms cells_nonempty
#print axioms Full.singleton
#print axioms positive_cost
#print axioms positive_length
#print axioms normalize_full
#print axioms compact_spheres
#print axioms exists_peak
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x : ι → ℝ}

structure Good (p : ι → β) (C : Matrix ι ι ℝ) : Prop where
  onto : Function.Surjective p
  nn : ∀ i j,0≤C i j
  tr : Cᵀ=C
  quad : ∀ y,0≤qform C y
  reaches : ∀ i,∃ j,0<C i j ∧ ∀ k,p k=p j → k=j

theorem Good.gradient (h : Good p C) (hf : Full p x) (i : ι) : 0<(C *ᵥ x) i := by
  obtain ⟨j,hj,hs⟩ := h.reaches i
  exact sum_pos' (fun k _ => mul_nonneg (h.nn i k) (hf.1 k))
    ⟨j,mem_univ _,mul_pos hj (by rw [hf.singleton j hs];norm_num)⟩

omit [DecidableEq β] in
theorem symmetric_value (hc : Cᵀ=C) (u v : ι → ℝ) :
    u ⬝ᵥ C *ᵥ v=v ⬝ᵥ C *ᵥ u := by
  rw [Matrix.dotProduct_mulVec,←Matrix.mulVec_transpose,hc,dotProduct_comm]

omit [DecidableEq β] in
theorem Good.support (h : Good p C) (x y : ι → ℝ) :
    2*(y ⬝ᵥ C *ᵥ x) ≤ qform C y+qform C x := by
  have e := h.quad (y-x)
  rw [qform,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,
    symmetric_value h.tr x y] at e
  unfold qform
  linarith

theorem decompose {g : ι → ℝ} (hp : Function.Surjective p) (hg : ∀ i,0<g i) (i : ι) :
    length p g (p i)*normalize p g i=g i := by
  rw [normalize,mul_div_cancel₀ _ (positive_length hp hg _).ne']

theorem cost_match [Fintype β] {g : ι → ℝ} (hp : Function.Surjective p)
    (hg : ∀ i,0<g i) (hx : Full p x) :
    ∑ i,length p g (p i)*(x i-normalize p g i)^2 =
      2*(normalize p g ⬝ᵥ g-x ⬝ᵥ g) := by
  let u := normalize p g
  let w := length p g
  have e (i : ι) : w (p i)*(x i-u i)^2=
      w (p i)*(x i)^2-w (p i)*(u i)^2+2*(u i*g i-x i*g i) := by
    have h : w (p i)*u i=g i := decompose hp hg i
    rw [←h]
    ring
  change ∑ i,w (p i)*(x i-u i)^2=2*(u ⬝ᵥ g-x ⬝ᵥ g)
  simp only [e,sum_add_distrib,sum_sub_distrib,←mul_sum]
  rw [←collect_bill,←collect_bill,hx.payment,(normalize_full hp hg).payment,sub_self,zero_add]
  rfl
#print axioms Good.gradient
#print axioms symmetric_value
#print axioms Good.support
#print axioms decompose
#print axioms cost_match
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x : ι → ℝ}

structure Aligned (p : ι → β) (C : Matrix ι ι ℝ) (x : ι → ℝ) (w : β → ℝ) : Prop where
  unit : Full p x
  pos : ∀ i,0<x i
  price : ∀ b,0<w b
  fixed : ∀ i,(C *ᵥ x) i=w (p i)*x i

theorem Good.improves (h : Good p C) (hf : Full p x) :
    (∑ i,length p (C *ᵥ x) (p i)*(x i-normalize p (C *ᵥ x) i)^2) ≤
      qform C (normalize p (C *ᵥ x))-qform C x := by
  rw [cost_match h.onto (h.gradient hf) hf]
  have e := h.support x (normalize p (C *ᵥ x))
  unfold qform at e ⊢
  linarith

theorem Good.align (h : Good p C) (hf : Full p x)
    (hm : ∀ y,Full p y → qform C y≤qform C x) :
    Aligned p C x (length p (C *ᵥ x)) := by
  have hg := h.gradient hf
  have hp := positive_length h.onto hg
  have e := (h.improves hf).trans (sub_nonpos.mpr (hm _ (normalize_full h.onto hg)))
  have h0 (i : ι) (_ : i∈univ) :
      0≤length p (C *ᵥ x) (p i)*(x i-normalize p (C *ᵥ x) i)^2 :=
    mul_nonneg (hp _).le (sq_nonneg _)
  have hx (i : ι) : x i=normalize p (C *ᵥ x) i := by
    have hz := (sum_eq_zero_iff_of_nonneg h0).mp (le_antisymm e (sum_nonneg h0)) i (mem_univ _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hz).resolve_left (hp _).ne'))
  refine ⟨hf,?_,hp,?_⟩
  · intro i
    rw [hx i]
    exact div_pos (hg i) (hp _)
  intro i
  rw [hx i,decompose h.onto hg]

theorem Good.solution (h : Good p C) : ∃ x w, Aligned p C x w := by
  obtain ⟨x,hx,hm⟩ := exists_peak h.onto C
  exact ⟨x,_,h.align hx hm⟩

variable {w : β → ℝ}

theorem Aligned.total (h : Aligned p C x w) : qform C x=∑ b,w b := by
  rw [←h.unit.payment,collect_bill,qform,dotProduct]
  apply sum_congr rfl
  intro i _
  rw [h.fixed]
  ring

theorem Aligned.norm_pos [Nonempty β] (h : Aligned p C x w) : 0<qform C x := by
  rw [h.total]
  exact sum_pos (fun b _ => h.price b) univ_nonempty
#print axioms Good.improves
#print axioms Good.align
#print axioms Good.solution
#print axioms Aligned.total
#print axioms Aligned.norm_pos
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x : ι → ℝ} {w : β → ℝ}

theorem diagonal_transform (hc : Cᵀ=C) (x y : ι → ℝ) :
    (∑ i,∑ j,C i j*x i*x j*(y i-y j)^2) =
      2*((∑ i, (C *ᵥ x) i*x i*(y i)^2)-qform C (fun i => x i*y i)) := by
  have hs (i j : ι) : C j i=C i j := congrFun (congrFun hc i) j
  have e : (∑ i,∑ j,C i j*x i*x j*(y i)^2)=∑ i,(C *ᵥ x) i*x i*(y i)^2 := by
    apply sum_congr rfl
    intro i _
    rw [mulVec,dotProduct,sum_mul,sum_mul]
    exact sum_congr rfl (fun j _ => by ring)
  have e' : (∑ i,∑ j,C i j*x i*x j*(y j)^2)=∑ i,(C *ᵥ x) i*x i*(y i)^2 := by
    rw [sum_comm,←e]
    apply sum_congr rfl
    intro i _
    apply sum_congr rfl
    intro j _
    rw [hs i j];ring
  have f (i j : ι) : C i j*x i*x j*(y i-y j)^2=
      C i j*x i*x j*(y i)^2+C i j*x i*x j*(y j)^2-2*(x i*y i*(C i j*(x j*y j))) := by ring
  simp only [f,sum_sub_distrib,sum_add_distrib,e,e',←mul_sum]
  rw [qform,dotProduct]
  simp only [mulVec,dotProduct]
  ring

theorem price_domination (hc : Cᵀ=C) (hn : ∀ i j,0≤C i j) (hp : ∀ i,0<x i)
    (hw : ∀ i,(C *ᵥ x) i≤w (p i)*x i) (v : ι → ℝ) : qform C v≤bill p v w := by
  let y : ι → ℝ := fun i => v i / x i
  have he (i : ι) : x i*y i=v i := mul_div_cancel₀ _ (hp i).ne'
  have hs : 0≤∑ i,∑ j,C i j*x i*x j*(y i-y j)^2 :=
    sum_nonneg fun i _ => sum_nonneg fun j _ =>
      mul_nonneg (mul_nonneg (mul_nonneg (hn i j) (hp i).le) (hp j).le) (sq_nonneg _)
  rw [diagonal_transform hc,show (fun i => x i*y i)=v from funext he] at hs
  rw [collect_bill]
  refine le_trans (sub_nonneg.mp (nonneg_of_mul_nonneg_right hs (by norm_num : (0:ℝ)<2))) ?_
  apply sum_le_sum
  intro i _
  calc
    _ ≤ w (p i)*x i*x i*y i^2 :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (hw i) (hp i).le) (sq_nonneg _)
    _ = _ := by rw [←he i];ring

theorem Aligned.upper (h : Aligned p C x w) (hc : Good p C) (v : ι → ℝ) :
    qform C v≤bill p v w := price_domination hc.tr hc.nn h.pos (fun i => (h.fixed i).le) v
#print axioms diagonal_transform
#print axioms price_domination
#print axioms Aligned.upper
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x : ι → ℝ} {w : β → ℝ}

noncomputable def tariff (w : β → ℝ) (b : β) := w b / ∑ c,w c

def feasible (p : ι → β) (C : Matrix ι ι ℝ) : Set ℝ :=
    {r | ∃ v,Prices v ∧ Secures p C v r}

omit [DecidableEq β] in
theorem actual_prices (h : ∀ b,0≤w b) (ht : 0<∑ b,w b) : Prices (tariff w) := by
  refine ⟨fun i => div_nonneg (h i) ht.le,?_⟩
  simp only [tariff,←sum_div,div_self ht.ne']

theorem scale_bill (p : ι → β) (v : ι → ℝ) (w : β → ℝ) :
    bill p v (tariff w)=bill p v w/(∑ b,w b) := by
  simp only [bill,tariff,div_mul_eq_mul_div,←sum_div]

theorem trial_upper (h : Full p x) (hp : 0<qform C x) {r : ℝ} (hr : r∈feasible p C) :
    r≤(qform C x)⁻¹ := by
  obtain ⟨v,hv,he⟩ := hr
  have f := he x
  rwa [h.payment,hv.total,←le_div_iff₀ hp,one_div] at f

theorem cap_lower (ht : 0<∑ i,w i) (he : ∀ v,qform C v ≤ bill p v w) :
    Secures p C (tariff w) (∑ i,w i)⁻¹ := by
  intro v
  rw [scale_bill,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right (he v) ht.le

variable [Nonempty β]

theorem Aligned.prices (h : Aligned p C x w) : Prices (tariff w) :=
    actual_prices (fun i => (h.price i).le) (h.total ▸ h.norm_pos)

theorem Aligned.guarantee (h : Aligned p C x w) (hc : Good p C) :
    Secures p C (tariff w) (qform C x)⁻¹ := by
  rw [h.total]
  exact cap_lower (h.total ▸ h.norm_pos) (h.upper hc)

theorem Aligned.optimal (h : Aligned p C x w) (hc : Good p C) :
    IsGreatest (feasible p C) (qform C x)⁻¹ :=
  ⟨⟨_,h.prices,h.guarantee hc⟩,fun _ he => trial_upper h.unit h.norm_pos he⟩

theorem block_minimax (hc : Good p C) :
    ∃ x w,Aligned p C x w ∧ (∀ y,Full p y → qform C y≤qform C x) ∧
     IsGreatest (feasible p C) (qform C x)⁻¹ := by
  obtain ⟨x,w,h⟩ := hc.solution
  refine ⟨x,w,h,?_,h.optimal hc⟩
  intro y hy
  exact (h.upper hc y).trans_eq ((hy.payment w).trans h.total.symm)
#print axioms actual_prices
#print axioms scale_bill
#print axioms trial_upper
#print axioms cap_lower
#print axioms Aligned.prices
#print axioms Aligned.guarantee
#print axioms Aligned.optimal
#print axioms block_minimax
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β] [DecidableEq ι]
    {p : ι → β} {C : Matrix ι ι ℝ} {x : ι → ℝ} {w v : β → ℝ} {r : ℝ}

noncomputable def margin (p : ι → β) (C : Matrix ι ι ℝ) (v : β → ℝ) (r : ℝ) :=
    diagonal (fun i => v (p i))-r • C

theorem margin_form (p : ι → β) (C : Matrix ι ι ℝ) (v : β → ℝ) (r : ℝ) (x : ι → ℝ) :
    x ⬝ᵥ margin p C v r *ᵥ x=bill p x v-r*qform C x := by
  rw [margin,sub_mulVec,smul_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul,collect_bill,qform]
  congr 1
  rw [dotProduct]
  apply sum_congr rfl
  intro i _
  rw [mulVec_diagonal]
  ring

theorem secure_psd (hc : Cᵀ=C) (hv : Secures p C v r) :
    (margin p C v r).PosSemidef := by
  apply PosSemidef.of_dotProduct_mulVec_nonneg
  · rw [isHermitian_iff_isSymm,IsSymm,margin,transpose_sub,diagonal_transpose,transpose_smul,hc]
  intro x
  rw [star_trivial,margin_form,sub_nonneg]
  exact hv x

theorem full_tight (hc : Cᵀ=C) (hv : Secures p C v r) (hp : Prices v)
    (hf : Full p x) (ht : r*qform C x=1) (i : ι) :
    v (p i)*x i=r*(C *ᵥ x) i := by
  have hm := secure_psd hc hv
  have h0 : star x ⬝ᵥ margin p C v r *ᵥ x=0 := by
    rw [star_trivial,margin_form,hf.payment,hp.total,ht,sub_self]
  have e := congrFun (hm.dotProduct_mulVec_zero_iff.mp h0) i
  rwa [margin,sub_mulVec,smul_mulVec,Pi.sub_apply,mulVec_diagonal,Pi.smul_apply,smul_eq_mul,
    Pi.zero_apply,sub_eq_zero] at e

omit [DecidableEq ι] in
theorem Aligned.unique [Nonempty β] (h : Aligned p C x w) (hc : Good p C)
    (hp : Prices v) (hv : Secures p C v (qform C x)⁻¹) : v=tariff w := by
  classical
  funext b
  obtain ⟨i,rfl⟩ := hc.onto b
  have e := full_tight hc.tr hv hp h.unit (inv_mul_cancel₀ h.norm_pos.ne') i
  rw [h.fixed,←mul_assoc,h.total,←div_eq_inv_mul] at e
  exact mul_right_cancel₀ (h.pos i).ne' e
#print axioms margin_form
#print axioms secure_psd
#print axioms full_tight
#print axioms Aligned.unique
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι α β : Type} [Fintype ι] [Fintype α]
    {p : ι → β} {T : Matrix α ι ℝ}

noncomputable def gram (T : Matrix α ι ℝ) := Tᵀ*T

theorem gram_value (T : Matrix α ι ℝ) (h : ι → ℝ) :
    qform (gram T) h=(T *ᵥ h) ⬝ᵥ (T *ᵥ h) := by
  rw [qform,gram,←mulVec_mulVec,Matrix.dotProduct_mulVec,
    ←mulVec_transpose,transpose_transpose]

omit [Fintype ι] in
theorem gram_entry (T : Matrix α ι ℝ) (i j : ι) :
    gram T i j=∑ k,T k i*T k j := by
  simp [gram,Matrix.mul_apply]

theorem gram_ok (hp : Function.Surjective p) (ht : ∀ a i,0≤T a i)
    (hs : ∀ i,∃ j a,0<T a i ∧ 0<T a j ∧ ∀ k,p k=p j → k=j) :
    Good p (gram T) := by
  refine ⟨hp,?_,?_,?_,?_⟩
  · intro i j
    rw [gram_entry]
    exact sum_nonneg fun a _ => mul_nonneg (ht a i) (ht a j)
  · rw [gram,transpose_mul,transpose_transpose]
  · intro y
    rw [gram_value,dotProduct]
    exact sum_nonneg (fun a _ => mul_self_nonneg _)
  intro i
  obtain ⟨j,a,hi,hj,he⟩ := hs i
  refine ⟨j,?_,he⟩
  rw [gram_entry]
  exact sum_pos' (fun b _ => mul_nonneg (ht b i) (ht b j)) ⟨a,mem_univ _,mul_pos hi hj⟩

variable [Fintype β] [DecidableEq β]

def Guarantees (p : ι → β) (A : (α → ℝ) → ι → ℝ) (v : β → ℝ) (r : ℝ) :=
    ∀ x : α → ℝ,r*(x ⬝ᵥ x) ≤ bill p (A x) v

theorem residual_iff (A : (α → ℝ) → ι → ℝ) (v : β → ℝ) (r : ℝ)
    (left : ∀ x,T *ᵥ A x=x) (right : ∀ h,A (T *ᵥ h)=h) :
    Guarantees p A v r ↔ Secures p (gram T) v r := by
  constructor
  · intro hg h
    have e := hg (T *ᵥ h)
    rw [gram_value]
    rwa [right] at e
  intro hs x
  have e := hs (A x)
  rwa [gram_value,left] at e

theorem equal_cost [Nonempty β] (hp : Good p (gram T))
    {A : (α → ℝ) → ι → ℝ} (left : ∀ x,T *ᵥ A x=x) (right : ∀ h,A (T *ᵥ h)=h) :
    ∃ (x : α → ℝ) (w : β → ℝ),0<x ⬝ᵥ x ∧ Full p (A x) ∧ Prices w ∧
      Guarantees p A w (x ⬝ᵥ x)⁻¹ ∧
      (∀ v r,Prices v → Guarantees p A v r → r≤(x ⬝ᵥ x)⁻¹) ∧
      (∀ v,Prices v → Guarantees p A v (x ⬝ᵥ x)⁻¹ → v=w) := by
  obtain ⟨h,u,ha⟩ := hp.solution
  refine ⟨T *ᵥ h,tariff u,?_,?_,ha.prices,?_,?_,?_⟩
  · rw [←gram_value]
    exact ha.norm_pos
  · rw [right]
    exact ha.unit
  · rw [residual_iff A _ _ left right,←gram_value]
    exact ha.guarantee hp
  · intro v r pv hs
    rw [←gram_value]
    exact (ha.optimal hp).2 ⟨v,pv,(residual_iff A _ _ left right).mp hs⟩
  intro v pv hs
  rw [residual_iff A _ _ left right,←gram_value] at hs
  exact ha.unique hp pv hs
#print axioms gram_value
#print axioms gram_entry
#print axioms gram_ok
#print axioms residual_iff
#print axioms equal_cost
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
abbrev Times (L : ℕ) := Fin (L+1)
abbrev Slot (L : ℕ) := Times L × Bool
abbrev Kind (L : ℕ) := Bool ⊕ Fin L
abbrev ErrorSite (L : ℕ) := Bool ⊕ Fin L × Bool
abbrev History (L : ℕ) := Slot L → ℝ
abbrev Input (L : ℕ) := ErrorSite L → ℝ
variable {L : ℕ}

def label : ErrorSite L → Kind L
  | .inl b => .inl b
  | .inr (j,_) => .inr j

theorem all_labels (L : ℕ) : Function.Surjective (@label L) := by
  rintro (b|j)
  · exact ⟨.inl b,rfl⟩
  exact ⟨.inr (j,true),rfl⟩

theorem end_unique (b : Bool) (i : ErrorSite L) (hi : label i=Sum.inl b) :
    i=Sum.inl b := by
  rcases i with c|⟨j,s⟩ <;> simp_all [label]

noncomputable def forward (c s : ℝ) (x : History L) : Input L
  | .inl false => x (0,true)
  | .inl true => s*x (Fin.last L,false)-c*x (Fin.last L,true)
  | .inr (j,true) => (x (j.succ,true)-x (j.castSucc,true))/Real.sqrt 2
  | .inr (j,false) => (x (j.castSucc,false)-x (j.succ,false))/Real.sqrt 2

noncomputable def edgePrice (v : Kind L → ℝ) (x : History L) (i : Fin L) :=
    v (.inr i)/2*((x (i.castSucc,false)-x (i.succ,false))^2+
       (x (i.succ,true)-x (i.castSucc,true))^2)

noncomputable def clock (c s : ℝ) (v : Kind L → ℝ) (x : History L) :=
    v (.inl false)*x (0,true)^2+
    v (.inl true)*(s*x (Fin.last L,false)-c*x (Fin.last L,true))^2+∑ i,edgePrice v x i

theorem price_clock (c s : ℝ) (v : Kind L → ℝ) (x : History L) :
    bill label (forward c s x) v=clock c s v x := by
  rw [collect_bill,Fintype.sum_sum_type,Fintype.sum_bool,Fintype.sum_prod_type]
  simp only [Fintype.sum_bool,label,forward,clock,edgePrice,div_pow,Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  congr 1
  · ring
  apply sum_congr rfl
  intro j _
  ring

theorem history_norm (x : History L) :
    x ⬝ᵥ x=∑ i : Times L,(x (i,false)^2+x (i,true)^2) := by
  rw [dotProduct,Fintype.sum_prod_type]
  apply sum_congr rfl
  intro i _
  rw [Fintype.sum_bool]
  ring
#print axioms all_labels
#print axioms end_unique
#print axioms price_clock
#print axioms history_norm
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {L : ℕ} {c s : ℝ}

noncomputable def rebuild (L : ℕ) (c s : ℝ) : Matrix (Slot L) (ErrorSite L) ℝ :=
  Matrix.of fun i j =>
    match i,j with
    | (_,true),.inl false => 1
    | (_,true),.inl true => 0
    | (t,true),.inr (k,true) => if k.val<t.val then Real.sqrt 2 else 0
    | (_,true),.inr (_,false) => 0
    | (_,false),.inl false => c/s
    | (_,false),.inl true => 1/s
    | (_,false),.inr (_,true) => Real.sqrt 2*c/s
    | (t,false),.inr (k,false) => if t.val≤k.val then Real.sqrt 2 else 0

theorem rebuild_pos (L : ℕ) (hc : 0≤c) (hs : 0<s) (i : Slot L) (j : ErrorSite L) :
    0≤rebuild L c s i j := by
  rcases i with ⟨t,_|_⟩ <;> rcases j with (_|_)|⟨u,_|_⟩ <;> simp [rebuild] <;> positivity

theorem end_reached (L : ℕ) (c : ℝ) (hs : 0<s) (j : ErrorSite L) :
    ∃ k a, 0<rebuild L c s a j ∧ 0<rebuild L c s a k ∧
      ∀ i,label i=label k → i=k := by
  rcases j with (_|_)|⟨k,_|_⟩
  · exact ⟨.inl false,(Fin.last L,true),by simp [rebuild],by simp [rebuild],end_unique _⟩
  · exact ⟨.inl true,(0,false),by simp [rebuild,hs],by simp [rebuild,hs],end_unique _⟩
  · exact ⟨.inl true,(0,false),by simp [rebuild],by simp [rebuild,hs],end_unique _⟩
  exact ⟨.inl false,(Fin.last L,true),by simp [rebuild,k.isLt],by simp [rebuild],end_unique _⟩

theorem clock_good (L : ℕ) (hc : 0≤c) (hs : 0<s) :
    Good label (gram (rebuild L c s)) :=
  gram_ok (all_labels L) (rebuild_pos L hc hs) (end_reached _ _ hs)

theorem value_second (v : Input L) (c s : ℝ) (t : Times L) :
    (rebuild L c s *ᵥ v) (t,true)=v (.inl false)+
      ∑ j : Fin L,if j.val<t.val then Real.sqrt 2*v (.inr (j,true)) else 0 := by
  simp [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,
    rebuild,ite_mul]

theorem final_second (v : Input L) (c s : ℝ) :
    (rebuild L c s *ᵥ v) (Fin.last L,true)=v (.inl false)+
      ∑ j : Fin L,Real.sqrt 2*v (.inr (j,true)) := by
  rw [value_second]
  simp

theorem value_first (v : Input L) (c s : ℝ) (t : Times L) :
    (rebuild L c s *ᵥ v) (t,false)=
      (v (.inl true)+c*(rebuild L c s *ᵥ v) (Fin.last L,true))/s+
      ∑ j : Fin L,if t.val≤j.val then Real.sqrt 2*v (.inr (j,false)) else 0 := by
  rw [final_second,mul_add,mul_sum,add_div,add_div,sum_div]
  simp only [mulVec,dotProduct,Fintype.sum_sum_type,Fintype.sum_prod_type,Fintype.sum_bool,
    rebuild,of_apply,ite_mul,zero_mul,sum_add_distrib,div_mul_eq_mul_div,←sum_div,
    ←mul_sum,one_mul]
  ring
#print axioms rebuild_pos
#print axioms end_reached
#print axioms clock_good
#print axioms value_second
#print axioms final_second
#print axioms value_first
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {L : ℕ}

theorem prefix_diff (f : Fin L → ℝ) (k : Fin L) :
    (∑ j : Fin L,if j.val<k.succ.val then f j else 0) -
    (∑ j : Fin L,if j.val<k.castSucc.val then f j else 0) = f k := by
  rw [←sum_sub_distrib,sum_eq_single k]
  · simp
  · intro j _ hj
    rw [Fin.val_castSucc]
    by_cases h : j.val < k.val
    · rw [ite_eq_left (by simp;omega),ite_eq_left h,sub_self]
    have h' : k.val < j.val := by omega
    rw [ite_eq_right (by simp;omega),ite_eq_right h,sub_self]
  simp

theorem suffix_diff (f : Fin L → ℝ) (k : Fin L) :
    (∑ j : Fin L,if k.castSucc.val≤j.val then f j else 0) -
    (∑ j : Fin L,if k.succ.val≤j.val then f j else 0) = f k := by
  rw [←sum_sub_distrib,sum_eq_single k]
  · simp
  · intro j _ hj
    rw [Fin.val_castSucc]
    by_cases h : k.val ≤ j.val
    · have h' : k.val < j.val := by omega
      rw [ite_eq_left h,ite_eq_left (by simp;omega),sub_self]
    rw [ite_eq_right h,ite_eq_right (by simp;omega),sub_self]
  simp

theorem read_after_write (c : ℝ) {s : ℝ} (hs : 0<s) (v : Input L) :
    forward c s (rebuild L c s *ᵥ v)=v := by
  have hp : Real.sqrt 2≠0 := by positivity
  funext i
  rcases i with (_|_)|⟨k,_|_⟩
  · simp [forward,value_second]
  · rw [forward,value_first]
    simp only [Fin.val_last,show ∀ j : Fin L,¬ L≤j.val from fun j => not_le.mpr j.isLt,ite_false,
      sum_const_zero,add_zero]
    field_simp
    ring
  · rw [forward,value_first,value_first,add_sub_add_left_eq_sub,
      suffix_diff (fun j => Real.sqrt 2*v (.inr (j,false))) k]
    exact mul_div_cancel_left₀ _ hp
  rw [forward,value_second,value_second,add_sub_add_left_eq_sub,
    prefix_diff (fun j => Real.sqrt 2*v (.inr (j,true))) k]
  exact mul_div_cancel_left₀ _ hp

#print axioms prefix_diff
#print axioms suffix_diff
#print axioms read_after_write
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {L : ℕ} {c s : ℝ}

theorem forward_injective (L : ℕ) (c : ℝ) (hs : 0<s) :
    Function.Injective (@forward L c s) := by
  intro x y e
  have hp : Real.sqrt 2≠0 := by positivity
  have hY : ∀ k:Times L,x (k,true)=y (k,true) := by
    refine Fin.induction ?_ ?_
    · exact congrFun e (.inl false)
    intro j ih
    have d := congrFun e (.inr (j,true))
    rwa [forward,forward,div_left_inj₀ hp,ih,sub_left_inj] at d
  have hX : ∀ k:Times L,x (k,false)=y (k,false) := by
    refine Fin.reverseInduction ?_ ?_
    · have d := congrFun e (.inl true)
      rw [forward,forward,hY,sub_left_inj] at d
      exact mul_left_cancel₀ hs.ne' d
    intro j ih
    have d := congrFun e (.inr (j,false))
    rwa [forward,forward,div_left_inj₀ hp,ih,sub_left_inj] at d
  funext i
  rcases i with ⟨k,_|_⟩
  · exact hX k
  exact hY k

theorem write_after_read (c : ℝ) (hs : 0<s) (x : History L) :
    rebuild L c s *ᵥ forward c s x=x :=
  forward_injective L c hs (read_after_write c hs (forward c s x))

def Floor (c s : ℝ) (v : Kind L → ℝ) (r : ℝ) :=
  ∀ x : History L,r*(x ⬝ᵥ x) ≤ clock c s v x

theorem floor_iff (c s : ℝ) (v : Kind L → ℝ) (r : ℝ) :
    Floor c s v r ↔ Guarantees label (forward c s) v r := by
  simp only [Floor,Guarantees,price_clock]

theorem clock_optimum (L : ℕ) (hc : 0≤c) (hs : 0<s) :
    ∃ (x : History L) (w : Kind L → ℝ),0<x ⬝ᵥ x ∧ Full label (forward c s x) ∧ Prices w ∧
      Floor c s w (x ⬝ᵥ x)⁻¹ ∧
      (∀ (v : Kind L → ℝ) r,Prices v → Floor c s v r → r≤(x ⬝ᵥ x)⁻¹) ∧
      (∀ v,Prices v → Floor c s v (x ⬝ᵥ x)⁻¹ → v=w) := by
  simp only [floor_iff]
  exact equal_cost (clock_good L hc hs) (write_after_read _ hs) (read_after_write _ hs)

theorem ideal_worst (L : ℕ) :
    ∃ (x : History L) (w : Kind L → ℝ),0<x ⬝ᵥ x ∧ Full label (forward 0 1 x) ∧ Prices w ∧
      Floor 0 1 w (x ⬝ᵥ x)⁻¹ ∧
      (∀ (v : Kind L → ℝ) r,Prices v → Floor 0 1 v r → r≤(x ⬝ᵥ x)⁻¹) ∧
      (∀ v,Prices v → Floor 0 1 v (x ⬝ᵥ x)⁻¹ → v=w) :=
  clock_optimum L le_rfl one_pos

#print axioms forward_injective
#print axioms write_after_read
#print axioms floor_iff
#print axioms clock_optimum
#print axioms ideal_worst
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x y z : ι → ℝ} {v w : β → ℝ}

omit [Fintype β] in
theorem Good.full_pos [Nonempty β] (hc : Good p C) (hf : Full p x) :
    0<qform C x := by
  obtain ⟨i,hi,hh⟩ := hc.reaches (Classical.choose (hc.onto (Classical.arbitrary β)))
  apply sum_pos' (f:=fun j => x j * (C *ᵥ x) j)
  · exact fun j _ => mul_nonneg (hf.1 j) (hc.gradient hf j).le
  exact ⟨i,mem_univ _,mul_pos (by rw [hf.singleton i hh];norm_num) (hc.gradient hf i)⟩

theorem certificate [Nonempty β] (hc : Good p C) (hf : Full p x) (hp : ∀ i,0<x i)
    (hv : ∀ i,(C *ᵥ x) i ≤ v (p i)*x i) (hm : Aligned p C y w) :
    Prices (tariff v) ∧ Secures p C (tariff v) (∑ b,v b)⁻¹ ∧
      (∑ b,v b)⁻¹≤(qform C y)⁻¹ ∧ (qform C y)⁻¹≤(qform C x)⁻¹ := by
  have hu := price_domination hc.tr hc.nn hp hv
  have ht : 0<∑ b,v b := (hc.full_pos hf).trans_le ((hu x).trans_eq (hf.payment v))
  have ha : ∀ b,0≤v b := by
    intro b
    obtain ⟨i,rfl⟩ := hc.onto b
    exact (pos_of_mul_pos_left ((hc.gradient hf i).trans_le (hv i)) (hp i).le).le
  have hb := actual_prices ha ht
  have hg := cap_lower ht hu
  exact ⟨hb,hg,(hm.optimal hc).2 ⟨_,hb,hg⟩,trial_upper hf (hc.full_pos hf) (hm.optimal hc).1⟩

noncomputable def advance (p : ι → β) (C : Matrix ι ι ℝ) (x : ι → ℝ) :=
  normalize p (C *ᵥ x)

omit [Fintype β] in
theorem Good.move (hc : Good p C) (hx : Full p x) : Full p (advance p C x) :=
    normalize_full hc.onto (hc.gradient hx)

theorem Good.step_bound (hc : Good p C) (hx : Full p x) (hz : Full p z) :
    qform C z - qform C (z-x) ≤ qform C (advance p C x) := by
  have hg := hc.gradient hx
  have hl := positive_length hc.onto hg
  have ha := (sum_nonneg (s:=univ) (fun i _ =>
    mul_nonneg (hl (p i)).le (sq_nonneg (z i-normalize p (C *ᵥ x) i)))).trans_eq
       (cost_match hc.onto hg hz)
  have hb := hc.support x (normalize p (C *ᵥ x))
  rw [qform,qform,mulVec_sub,sub_dotProduct,dotProduct_sub,dotProduct_sub,symmetric_value hc.tr x z]
  unfold qform at hb
  unfold advance qform
  linarith

theorem expansion (hc : Cᵀ=C) (x y : ι → ℝ) :
    qform C (x-y)=qform C x+qform C y-2*(x ⬝ᵥ C *ᵥ y) := by
  simp only [qform,mulVec_sub,sub_dotProduct,dotProduct_sub,symmetric_value hc y x]
  ring

#print axioms Good.full_pos
#print axioms certificate
#print axioms Good.move
#print axioms Good.step_bound
#print axioms expansion
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] {C : Matrix ι ι ℝ}

noncomputable def pairs (C : Matrix ι ι ℝ) (f : ι → ι → ℝ) := ∑ i,∑ j,C i j*f i j

theorem pair_bound {f g : ι → ι → ℝ} (hn : ∀ i j, 0≤C i j) (h : ∀ i j, f i j ≤ g i j) :
    pairs C f≤pairs C g :=
  sum_le_sum fun i _ => sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (h i j) (hn i j)

theorem pair_sum (C : Matrix ι ι ℝ) (f g : ι → ι → ℝ) :
    pairs C (fun i j => f i j+g i j)=pairs C f+pairs C g := by
  simp only [pairs,mul_add,sum_add_distrib]

theorem pair_scale (C : Matrix ι ι ℝ) (a : ℝ) (f : ι → ι → ℝ) :
    pairs C (fun i j => a*f i j)=a*pairs C f := by
  simp only [pairs,mul_sum,mul_left_comm a]

theorem pair_product (C : Matrix ι ι ℝ) (f g : ι → ℝ) :
    pairs C (fun i j => f i*g j)=f ⬝ᵥ C *ᵥ g := by
  simp only [pairs,dotProduct,mulVec,mul_sum]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem pair_split (hc : Cᵀ=C) (f g : ι → ℝ) :
    pairs C (fun i j => f i*g j+g i*f j)=2*(f ⬝ᵥ C *ᵥ g) := by
  rw [pair_sum,pair_product,pair_product,symmetric_value hc g f,two_mul]

variable [DecidableEq β] {p : ι → β} {e x y : ι → ℝ}

def Ends (p : ι → β) (e : ι → ℝ) :=
  ∀ i,e i=0 ∨ (e i=1 ∧ ∀ k,p k=p i → k=i)

theorem Ends.fixed (he : Ends p e) (hx : Full p x) (i : ι) :
    e i=0 ∨ (e i=1 ∧ x i=1) := (he i).imp_right fun h => ⟨h.1,hx.singleton i h.2⟩

theorem Ends.equal (he : Ends p e) (hx : Full p x) (hy : Full p y) (i : ι) :
    e i=0 ∨ (e i=1 ∧ x i=1 ∧ y i=1) :=
  (he i).imp_right fun h => ⟨h.1,hx.singleton i h.2,hy.singleton i h.2⟩

theorem end_square (he : Ends p e) (hx : Full p x) (hy : Full p y)
    (hp : ∀ i,0<y i) (i j : ι) :
    2*((x-y) i*(x-y) j) ≤
      ((x-y) i^2/y i)*(y-e) j+(y-e) i*((x-y) j^2/y j) := by
  have ha := hp i
  have hb := hp j
  rcases he.equal hx hy i with hi|⟨ei,xi,yi⟩
  · rcases he.equal hx hy j with hj|⟨ej,xj,yj⟩
    · simp only [Pi.sub_apply,hi,hj,sub_zero]
      field_simp
      nlinarith [sq_nonneg ((x i-y i)*y j-(x j-y j)*y i)]
    simp [xj,yj,ej]
  simp [xi,yi,ei]

#print axioms pair_bound
#print axioms pair_sum
#print axioms pair_scale
#print axioms pair_product
#print axioms pair_split
#print axioms Ends.fixed
#print axioms Ends.equal
#print axioms end_square
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {e x y : ι → ℝ} {w : β → ℝ} {k : ℝ}

theorem Aligned.without_ends (h : Aligned p C y w) (hc : Good p C)
    (he : Ends p e) (hx : Full p x) (ha : ∀ i,k*(C *ᵥ y) i≤(C *ᵥ e) i) :
    qform C (x-y) ≤ (1-k)*bill p (x-y) w := by
  let f : ι → ℝ := fun i => (x-y) i^2/y i
  have h0 : pairs C (fun i j => 2*((x-y) i*(x-y) j)) ≤
      pairs C (fun i j => f i*(y-e) j+(y-e) i*f j) :=
    pair_bound hc.nn (end_square he hx h.unit h.pos)
  rw [pair_scale,pair_product,pair_split hc.tr] at h0
  refine (le_of_mul_le_mul_left h0 (by norm_num : (0:ℝ)<2)).trans ?_
  rw [dotProduct,collect_bill,mul_sum]
  apply sum_le_sum
  intro i _
  have hy := h.pos i
  rw [mulVec_sub,Pi.sub_apply]
  have hn : 0≤f i := div_nonneg (sq_nonneg _) hy.le
  calc
    _ ≤ f i*((C *ᵥ y) i-k*(C *ᵥ y) i) :=
      mul_le_mul_of_nonneg_left (sub_le_sub_left (ha i) _) hn
    _ = _ := by rw [h.fixed];dsimp [f];field_simp

theorem Aligned.gap_identity (h : Aligned p C y w) (hc : Good p C) (hx : Full p x) :
    qform C y-qform C x=bill p (x-y) w-qform C (x-y) := by
  have e : bill p (x-y) w=bill p x w+bill p y w-2*(x ⬝ᵥ C *ᵥ y) := by
    simp only [collect_bill,Pi.sub_apply,dotProduct,mul_sum,←sum_add_distrib,←sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [h.fixed]
    ring
  rw [e,expansion hc.tr,hx.payment,h.unit.payment,←h.total]
  ring

theorem Aligned.growth (h : Aligned p C y w) (hc : Good p C)
    (he : Ends p e) (hx : Full p x) (ha : ∀ i,k*(C *ᵥ y) i≤(C *ᵥ e) i) :
    k*bill p (x-y) w≤qform C y-qform C x := by
  rw [h.gap_identity hc hx]
  linarith [h.without_ends hc he hx ha]

theorem pay_nonneg (p : ι → β) (v : ι → ℝ) (hw : ∀ i,0<w i) :
    0≤bill p v w := by
  rw [collect_bill]
  exact sum_nonneg fun _ _ => mul_nonneg (hw _).le (sq_nonneg _)

#print axioms Aligned.without_ends
#print axioms Aligned.gap_identity
#print axioms Aligned.growth
#print axioms pay_nonneg
end ClockPrices

namespace ClockPrices
open Finset

variable {k x y a b : ℝ}

noncomputable def mix (k x y : ℝ) := Real.sqrt ((1-k^2)*x^2+k^2*y^2)
noncomputable def excess (k x y : ℝ) := mix k x y-((1-k^2)*x+k^2*y)

theorem mix_pos (k x y : ℝ) : 0≤mix k x y := Real.sqrt_nonneg _

theorem mix_square (hk : 0≤k) (hu : k≤1/2) (x y : ℝ) :
    mix k x y^2=(1-k^2)*x^2+k^2*y^2 :=
  Real.sq_sqrt (add_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _))
    (mul_nonneg (sq_nonneg _) (sq_nonneg _)))

theorem mix_one (k : ℝ) : mix k 1 1=1 := by simp [mix]

theorem excess_one (k : ℝ) : excess k 1 1=0 := by simp [excess,mix_one]

theorem excess_mul (hk : 0≤k) (hu : k≤1/2) (x y : ℝ) :
    excess k x y*(mix k x y+((1-k^2)*x+k^2*y))= k^2*(1-k^2)*(y-x)^2 := by
  rw [excess,mul_comm,←sq_sub_sq,mix_square hk hu]
  ring

theorem mix_product (hk : 0≤k) (hu : k≤1/2) (x y a b : ℝ) :
    (1-k^2)*(x*a)+k^2*(y*b)≤mix k x y*mix k a b := by
  have h : ((1-k^2)*(x*a)+k^2*(y*b))^2 ≤ (mix k x y*mix k a b)^2 := by
    rw [mul_pow,mix_square hk hu,mix_square hk hu]
    have hh := mul_nonneg (mul_nonneg (sq_nonneg k) (show 0≤1-k^2 by nlinarith)) (sq_nonneg (x*b-y*a))
    linarith only [hh]
  exact le_of_sq_le_sq h (mul_nonneg (mix_pos _ _ _) (mix_pos _ _ _))

theorem excess_ge (hk : 0≤k) (hu : k≤1/2) (x y : ℝ) :
    0≤excess k x y := by
  have he := mix_product hk hu x y 1 1
  rw [mix_one,mul_one,mul_one,mul_one] at he
  exact sub_nonneg.mpr he

theorem mix_le (hk : 0≤k) (hu : k≤1/2) (hx : 0≤x) (hy : 0≤y) :
    mix k x y ≤ x+k*y := by
  apply le_of_sq_le_sq _ (by positivity)
  rw [mix_square hk hu]
  linarith only [mul_nonneg (mul_nonneg hk hx) hy,sq_nonneg (k*x)]

theorem mix_radius (hk : 0≤k) (hu : k≤1/2) (hx : 0≤x) (hy : 0≤y) :
    (mix k x y-x)^2≤(k^2)^2*(x-y)^2+2*k*y*excess k x y := by
  have h : mix k x y+((1-k^2)*x+k^2*y) ≤ 2*(x+k*y) := by
    linarith only [mix_le hk hu hx hy,mul_nonneg (sq_nonneg k) hx,
      mul_nonneg (show 0≤k-k^2 by nlinarith) hy]
  have hc := mul_le_mul_of_nonneg_left h (excess_ge hk hu x y)
  rw [excess_mul hk hu] at hc
  have hr : (mix k x y-x)^2 = k^2*(y-x)^2-2*x*excess k x y := by
    rw [excess]
    linear_combination mix_square hk hu x y
  rw [hr]
  linarith only [hc]

#print axioms mix_pos
#print axioms mix_square
#print axioms mix_one
#print axioms excess_one
#print axioms excess_mul
#print axioms mix_product
#print axioms excess_ge
#print axioms mix_le
#print axioms mix_radius
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {e x y : ι → ℝ} {k : ℝ}

noncomputable def liftMix (k : ℝ) (x y : ι → ℝ) : ι → ℝ := fun i => mix k (x i) (y i)
noncomputable def drift (k : ℝ) (x y : ι → ℝ) : ι → ℝ := fun i => excess k (x i) (y i)

theorem Full.lift (hx : Full p x) (hy : Full p y) (hk : 0≤k) (hu : k≤1/2) :
    Full p (liftMix k x y) := by
  refine ⟨fun i => mix_pos _ _ _,?_⟩
  intro b
  simp only [cost,liftMix,mix_square hk hu,sum_add_distrib,←mul_sum]
  change (1-k^2)*cost p x b+k^2*cost p y b=1
  rw [hx.2,hy.2];ring

theorem Ends.excess (he : Ends p e) (hx : Full p x) (hy : Full p y)
    (hk : 0≤k) (hu : k≤1/2) (i j : ι) :
    ((1-k^2)*(x i*x j)+k^2*(y i*y j))+(drift k x y i*e j+e i*drift k x y j) ≤
      liftMix k x y i*liftMix k x y j := by
  rcases he.equal hx hy i with hi|⟨hi,xi,yi⟩
  · rcases he.equal hx hy j with hj|⟨hj,xj,yj⟩
    · simpa [hi,hj,liftMix] using mix_product hk hu (x i) (y i) (x j) (y j)
    simp only [liftMix,drift,hi,hj,xj,yj,mix_one,ClockPrices.excess]
    linarith
  simp only [liftMix,drift,hi,xi,yi,mix_one,ClockPrices.excess]
  linarith

theorem shifted_jensen (hc : Good p C) (he : Ends p e) (hx : Full p x) (hy : Full p y)
    (hk : 0≤k) (hu : k≤1/2) :
    (1-k^2)*qform C x+k^2*qform C y+2*(drift k x y ⬝ᵥ C *ᵥ e) ≤
      qform C (liftMix k x y) := by
  have h := pair_bound hc.nn (he.excess hx hy hk hu)
  rwa [pair_sum,pair_sum,pair_scale,pair_scale,pair_product,pair_product,
    pair_split hc.tr,pair_product] at h

#print axioms Full.lift
#print axioms Ends.excess
#print axioms shifted_jensen
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {e x y : ι → ℝ} {w : β → ℝ} {k : ℝ}

theorem Aligned.radius (h : Aligned p C y w) (hc : Good p C) (hx : Full p x)
    (ha : ∀ i,k*(C *ᵥ y) i≤(C *ᵥ e) i) (hk : 0≤k) (hu : k≤1/2) :
    qform C (liftMix k x y-x)≤
      (k^2)^2*bill p (x-y) w+2*(drift k x y ⬝ᵥ C *ᵥ e) := by
  refine (h.upper hc _).trans ?_
  rw [collect_bill,collect_bill,dotProduct,mul_sum,mul_sum,←sum_add_distrib]
  apply sum_le_sum
  intro i _
  have hr := mul_le_mul_of_nonneg_left (mix_radius hk hu (hx.1 i) (h.unit.1 i)) (h.price (p i)).le
  have he := mul_le_mul_of_nonneg_left (ha i) (excess_ge hk hu (x i) (y i))
  rw [h.fixed] at he
  simp only [Pi.sub_apply,liftMix,drift]
  linarith only [hr,he]

theorem Aligned.shrink (h : Aligned p C y w) (hc : Good p C)
    (he : Ends p e) (hx : Full p x) (ha : ∀ i,k*(C *ᵥ y) i≤(C *ᵥ e) i)
    (hk : 0≤k) (hu : k≤1/2) :
    qform C y-qform C (advance p C x) ≤ (1-k^2*(1-k))*(qform C y-qform C x) := by
  have h1 := hc.step_bound hx (hx.lift h.unit hk hu)
  have h2 := h.radius hc hx ha hk hu
  have h3 := shifted_jensen hc he hx h.unit hk hu
  have h4 := mul_le_mul_of_nonneg_left (h.growth hc he hx ha) (pow_nonneg hk 3)
  linarith only [h1,h2,h3,h4]

omit [Fintype β] in
theorem Good.tracks (hc : Good p C) (hx : Full p x) (n : ℕ) :
    Full p ((advance p C)^[n] x) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [Function.iterate_succ_apply'];exact hc.move ih

theorem Aligned.linear_rate (h : Aligned p C y w) (hc : Good p C)
    (he : Ends p e) (hx : Full p x) (ha : ∀ i,k*(C *ᵥ y) i≤(C *ᵥ e) i)
    (hk : 0≤k) (hu : k≤1/2) (n : ℕ) :
    qform C y-qform C ((advance p C)^[n] x) ≤
      (1-k^2*(1-k))^n*(qform C y-qform C x) := by
  have hb : 0≤1-k^2*(1-k) := by
    nlinarith [pow_nonneg hk 3]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc]
    exact (h.shrink hc he (hc.tracks hx n) ha hk hu).trans (mul_le_mul_of_nonneg_left ih hb)

#print axioms Aligned.radius
#print axioms Aligned.shrink
#print axioms Good.tracks
#print axioms Aligned.linear_rate
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {L : ℕ} {c s : ℝ} {y : Input L}

def anchors (L : ℕ) : Input L
  | .inl _ => 1
  | .inr _ => 0

theorem anchor_ok (L : ℕ) : Ends label (anchors L) := by
  rintro (b|⟨j,t⟩)
  · exact Or.inr ⟨rfl,end_unique b⟩
  exact Or.inl rfl

theorem anchor_second (L : ℕ) (c s : ℝ) (i : Times L) :
    (rebuild L c s *ᵥ anchors L) (i,true)=1 := by
  simp [value_second,anchors]

theorem anchor_first (L : ℕ) (c s : ℝ) (i : Times L) :
    (rebuild L c s *ᵥ anchors L) (i,false)=(1+c)/s := by
  rw [value_first,anchor_second]
  simp [anchors]

theorem sum_limit (P : Fin L → Prop) [DecidablePred P] (hy : Full label y) (b : Bool) :
    (∑ j : Fin L,if P j then Real.sqrt 2*y (.inr (j,b)) else 0) ≤ 2*(L:ℝ) := by
  have hh : Real.sqrt 2≤2 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0:ℝ)≤2)]
  calc
    _ ≤ ∑ _j : Fin L,(2:ℝ) := by
      apply sum_le_sum
      intro j _
      split
      · exact (mul_le_of_le_one_right (by positivity) (hy.bounds _)).trans hh
      norm_num
    _ = _ := by simp [mul_comm]

theorem second_limit (c s : ℝ) (hy : Full label y) (i : Times L) :
    (rebuild L c s *ᵥ y) (i,true) ≤ 1+2*(L:ℝ) := by
  rw [value_second]
  exact add_le_add (hy.bounds _) (sum_limit (fun j : Fin L => j.val < i.val) hy true)

theorem first_limit (hc : 0≤c) (hs : 0<s) (hu : s≤1) (hy : Full label y) (i : Times L) :
    (rebuild L c s *ᵥ y) (i,false) ≤ (1+2*(L:ℝ))*((1+c)/s) := by
  rw [value_first]
  refine (add_le_add (div_le_div_of_nonneg_right (add_le_add (hy.bounds _)
    (mul_le_mul_of_nonneg_left (second_limit c s hy _) hc)) hs.le)
    (sum_limit (fun j : Fin L => i.val≤j.val) hy false)).trans ?_
  field_simp
  linarith only [mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg (α:=ℝ) L)]

theorem clock_comparison (hc : 0≤c) (hs : 0<s) (hu : s≤1) (hy : Full label y)
    (i : Slot L) : (rebuild L c s *ᵥ y) i ≤ (1+2*(L:ℝ))*(rebuild L c s *ᵥ anchors L) i := by
  rcases i with ⟨j,_|_⟩
  · rw [anchor_first]
    exact first_limit hc hs hu hy j
  rw [anchor_second,mul_one]
  exact second_limit c s hy j

#print axioms anchor_ok
#print axioms anchor_second
#print axioms anchor_first
#print axioms sum_limit
#print axioms second_limit
#print axioms first_limit
#print axioms clock_comparison
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {L : ℕ} {c s : ℝ} {x y : Input L} {w : Kind L → ℝ}

noncomputable def fraction (L : ℕ) : ℝ := 1/(2*((L:ℝ)+1))

theorem fraction_pos (L : ℕ) : 0<fraction L := by unfold fraction;positivity
theorem fraction_le (L : ℕ) : fraction L≤1/2 := by
  unfold fraction
  field_simp
  linarith [Nat.cast_nonneg (α:=ℝ) L]

theorem gram_level (hc : 0≤c) (hs : 0<s) (hu : s≤1) (hy : Full label y) (i : ErrorSite L) :
    fraction L*(gram (rebuild L c s) *ᵥ y) i≤(gram (rebuild L c s) *ᵥ anchors L) i := by
  rw [gram,←mulVec_mulVec,←mulVec_mulVec,mulVec,dotProduct,mulVec,dotProduct,mul_sum]
  apply sum_le_sum
  intro j _
  rw [mul_left_comm]
  apply mul_le_mul_of_nonneg_left _ (rebuild_pos L hc hs j i)
  have ha : 0≤(rebuild L c s *ᵥ anchors L) j := by
    rcases j with ⟨k,_|_⟩
    · rw [anchor_first];positivity
    rw [anchor_second];norm_num
  rw [fraction,one_div,inv_mul_le_iff₀ (by positivity : 0<2*((L:ℝ)+1))]
  refine (clock_comparison hc hs hu hy j).trans ?_
  exact mul_le_mul_of_nonneg_right (by linarith) ha

theorem clock_speed (hc : 0≤c) (hs : 0<s) (hu : s≤1)
    (hm : Aligned label (gram (rebuild L c s)) y w) (hx : Full label x) (n : ℕ) :
    let C := gram (rebuild L c s)
    qform C y-qform C ((advance label C)^[n] x) ≤
      (1-fraction L^2*(1-fraction L))^n*(qform C y-qform C x) :=
  hm.linear_rate (clock_good L hc hs) (anchor_ok L) hx (gram_level hc hs hu hm.unit)
    (fraction_pos L).le (fraction_le L) n

theorem clock_certificate (hc : 0≤c) (hs : 0<s) (hx : Full label x) (hp : ∀ i,0<x i)
    {v : Kind L → ℝ} (hv : ∀ i,(gram (rebuild L c s) *ᵥ x) i ≤ v (label i)*x i) :
    Prices (tariff v) ∧ Floor c s (tariff v) (∑ b,v b)⁻¹ ∧
      ∀ (u : Kind L → ℝ) r,Prices u → Floor c s u r → r≤(qform (gram (rebuild L c s)) x)⁻¹ := by
  have hg := clock_good L hc hs
  obtain ⟨z,d,hz⟩ := hg.solution
  obtain ⟨hv0,hv1,_⟩ := certificate hg hx hp hv hz
  simp only [floor_iff,residual_iff _ _ _ (write_after_read c hs) (read_after_write c hs)]
  exact ⟨hv0,hv1,fun u r hu hr => trial_upper hx (hg.full_pos hx) ⟨u,hu,hr⟩⟩

#print axioms fraction_pos
#print axioms fraction_le
#print axioms gram_level
#print axioms clock_speed
#print axioms clock_certificate
end ClockPrices

namespace ClockPrices
open Finset

variable {L : ℕ}

theorem chain_edge {a b : ℝ} (ha : 0<a) (hb : 0<b) (u v : ℝ) :
    (1-b/a)*u^2+(1-a/b)*v^2≤(u-v)^2 := by
  field_simp
  linarith only [sq_nonneg (b*u-a*v)]

noncomputable def strain (x : Times L → ℝ) := ∑ j : Fin L,(x j.castSucc-x j.succ)^2

theorem add_ends (f g : Times L → ℝ) :
    (∑ i,(f i+g i)) = f 0+g (Fin.last L)+∑ j : Fin L,(g j.castSucc+f j.succ) := by
  rw [sum_add_distrib,Fin.sum_univ_succ f,Fin.sum_univ_castSucc g,sum_add_distrib]
  ring

theorem scalar_chain (f g : Times L → ℝ) (x : Times L → ℝ) (r : ℝ)
    (hr : ∀ i,f i+g i=r)
    (he : ∀ j : Fin L,g j.castSucc*x j.castSucc^2+f j.succ*x j.succ^2 ≤
      (x j.castSucc-x j.succ)^2) :
    r*(∑ i,x i^2) ≤ strain x+f 0*x 0^2+g (Fin.last L)*x (Fin.last L)^2 := by
  have e : (∑ i,(f i*x i^2+g i*x i^2)) = r*(∑ i,x i^2) := by
    simp only [←add_mul,hr,mul_sum]
  rw [←e,add_ends (fun i => f i*x i^2) (fun i => g i*x i^2),strain]
  linarith only [sum_le_sum (s:=univ) fun j _ => he j]

theorem path_potential {v a b : Times L → ℝ} {r : ℝ}
    (hv : ∀ i,0<v i) (he : ∀ i,a i+b i=(2-r)*v i)
    (ha : ∀ j : Fin L,a j.succ=v j.castSucc) (hb : ∀ j : Fin L,b j.castSucc=v j.succ)
    (x : Times L → ℝ) :
    r*(∑ i,x i^2) ≤ strain x+(1-a 0/v 0)*x 0^2+
      (1-b (Fin.last L)/v (Fin.last L))*x (Fin.last L)^2 := by
  apply scalar_chain (fun i => 1-a i/v i) (fun i => 1-b i/v i) x r
  · intro i
    have hp := hv i
    field_simp
    linarith [he i]
  intro j
  rw [ha,hb]
  exact chain_edge (hv _) (hv _) _ _

theorem terminal_boundary {a b c s : ℝ} (ha : 0<a) (hb : 0<b) (hc : 0≤c) (hs : 0≤s)
    (u v : ℝ) :
    (1-(a-2*s*(s*a-c*b))/a)*u^2+(1-(b+2*c*(s*a-c*b))/b)*v^2 ≤
      2*(s*u-c*v)^2 := by
  field_simp
  linarith only [mul_nonneg (mul_nonneg hc hs) (sq_nonneg (b*u-a*v))]

#print axioms chain_edge
#print axioms add_ends
#print axioms scalar_chain
#print axioms path_potential
#print axioms terminal_boundary
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {δ u a : ℝ}

noncomputable def bearing (a u : ℝ) (j : Times L) := a+2*(j.val:ℝ)*u

theorem bearing_start (L : ℕ) (a u : ℝ) : bearing a u (0 : Times L) = a := by simp [bearing]

theorem bearing_end (L : ℕ) (a u : ℝ) :
    bearing a u (Fin.last L)=a+2*(L:ℝ)*u := by simp [bearing]

theorem bearing_step (a u : ℝ) (j : Fin L) :
    bearing a u j.succ = bearing a u j.castSucc+2*u := by
  simp only [bearing,Fin.val_succ,Fin.val_castSucc,Nat.cast_add,Nat.cast_one]
  ring

theorem arc_chain {f : ℝ → ℝ}
    (he : ∀ t,f (t-2*u)+f (t+2*u)=2*cos (2*u)*f t)
    (hf : ∀ i : Times L,0<f (bearing a u i))
    (x : Times L → ℝ) :
    2*(1-cos (2*u))*(∑ i,x i^2) ≤ strain x+(1-f (a-2*u)/f a)*x 0^2+
      (1-f (a+2*(L:ℝ)*u+2*u)/f (a+2*(L:ℝ)*u))*x (Fin.last L)^2 := by
  have ee (i : Times L) :
      f (bearing a u i - 2*u)+f (bearing a u i + 2*u)=
        (2-2*(1-cos (2*u)))*f (bearing a u i) := by rw [he];ring
  have em (j : Fin L) : f (bearing a u j.succ-2*u) = f (bearing a u j.castSucc) := by
    rw [bearing_step,add_sub_cancel_right]
  have ep (j : Fin L) : f (bearing a u j.castSucc+2*u) = f (bearing a u j.succ) := by
    rw [bearing_step]
  simpa only [bearing_start,bearing_end] using
    path_potential (v:=fun i => f (bearing a u i)) (a:=fun i => f (bearing a u i-2*u))
      (b:=fun i => f (bearing a u i+2*u)) (r:=2*(1-cos (2*u))) hf ee em ep x

structure UniformAngle (L : ℕ) (δ u : ℝ) : Prop where
  pos : 0<u
  bound : δ≤π/2
  total : δ=2*((L:ℝ)+1)*u

theorem UniformAngle.standard (L : ℕ) (hp : 0<δ) (hb : δ≤π/2) :
    UniformAngle L δ (δ/(2*((L:ℝ)+1))) := by
  refine ⟨by positivity,hb,?_⟩
  field_simp

theorem UniformAngle.ends (h : UniformAngle L δ u) : u+2*(L:ℝ)*u=δ-u := by
  rw [h.total];ring

theorem UniformAngle.range (h : UniformAngle L δ u) (i : Times L) :
    0<bearing u u i ∧ bearing u u i < π/2 := by
  have hu := h.pos
  have hl : (i.val:ℝ)≤L := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold bearing
  exact ⟨by positivity,by linarith [mul_le_mul_of_nonneg_right hl hu.le,h.ends,h.bound]⟩

theorem UniformAngle.sine (h : UniformAngle L δ u) (i : Times L) : 0<sin (bearing u u i) :=
  sin_pos_of_pos_of_lt_pi (h.range i).1 (by linarith [(h.range i).2,pi_pos])

theorem UniformAngle.cosine (h : UniformAngle L δ u) (i : Times L) : 0<cos (bearing u u i) :=
  cos_pos_of_mem_Ioo ⟨by linarith [(h.range i).1,pi_pos],(h.range i).2⟩

theorem angle_cos (hp : 0<δ) (hb : δ≤π/2) : 0≤cos δ :=
  cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos],hb⟩

theorem angle_sin (hp : 0<δ) (hb : δ≤π/2) : 0<sin δ :=
  sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])

#print axioms bearing_start
#print axioms bearing_end
#print axioms bearing_step
#print axioms arc_chain
#print axioms UniformAngle.standard
#print axioms UniformAngle.ends
#print axioms UniformAngle.range
#print axioms UniformAngle.sine
#print axioms UniformAngle.cosine
#print axioms angle_cos
#print axioms angle_sin
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {δ u : ℝ}

theorem closing_gap (δ u : ℝ) :
    sin δ*cos (δ-u)-cos δ*sin (δ-u)=sin u := by
  rw [←sin_sub,sub_sub_cancel]

theorem reflect_cos (δ u : ℝ) :
    cos (δ+u)=cos (δ-u)-2*sin δ*(sin δ*cos (δ-u)-cos δ*sin (δ-u)) := by
  rw [closing_gap,cos_add,cos_sub];ring

theorem reflect_sin (δ u : ℝ) :
    sin (δ+u)=sin (δ-u)+2*cos δ*(sin δ*cos (δ-u)-cos δ*sin (δ-u)) := by
  rw [closing_gap,sin_add,sin_sub];ring

theorem UniformAngle.lower (h : UniformAngle L δ u) (x y : Times L → ℝ) :
    2*(1-cos (2*u))*((∑ i,x i^2)+(∑ i,y i^2)) ≤
      strain x+strain y+2*y 0^2+2*(sin δ*x (Fin.last L)-cos δ*y (Fin.last L))^2 := by
  have h1 := arc_chain (f:=cos) (u:=u) (a:=u) (fun t => by rw [cos_sub,cos_add];ring)
    h.cosine x
  have h2 := arc_chain (f:=sin) (u:=u) (a:=u) (fun t => by rw [sin_sub,sin_add];ring)
    h.sine y
  have he : 0<δ := by rw [h.total];have := h.pos;positivity
  have ci := h.cosine 0
  have si := h.sine 0
  have ce := h.cosine (Fin.last L)
  have se := h.sine (Fin.last L)
  rw [bearing_start] at ci si
  rw [bearing_end,h.ends] at ce se
  have h3 := terminal_boundary ce se (angle_cos he h.bound) (angle_sin he h.bound).le
    (x (Fin.last L)) (y (Fin.last L))
  rw [h.ends,show u-2*u = -u by ring,cos_neg,div_self ci.ne',
    show δ-u+2*u=δ+u by ring,reflect_cos] at h1
  rw [h.ends,show u-2*u = -u by ring,sin_neg,neg_div,div_self si.ne',
    show δ-u+2*u=δ+u by ring,reflect_sin] at h2
  linarith only [h1,h2,h3]

noncomputable def uniform (L : ℕ) : Kind L → ℝ := fun _ => 1/((L:ℝ)+2)

theorem uniform_prices (L : ℕ) : Prices (uniform L) := by
  refine ⟨fun i => by unfold uniform;positivity,?_⟩
  simp [uniform,Fintype.card_sum,Kind]
  field_simp
  ring

theorem uniform_cost (x : History L) (c s : ℝ) :
    clock c s (uniform L) x =
      (strain (fun i => x (i,false))+strain (fun i => x (i,true))+
      2*x (0,true)^2+2*(s*x (Fin.last L,false)-c*x (Fin.last L,true))^2)/
        (2*((L:ℝ)+2)) := by
  unfold clock uniform
  simp only [strain,edgePrice,mul_add,sum_add_distrib,←mul_sum]
  have ee : (∑ j : Fin L,(x (j.succ,true)-x (j.castSucc,true))^2)=
      ∑ j : Fin L,(x (j.castSucc,true)-x (j.succ,true))^2 :=
    sum_congr rfl (fun _ _ => by ring)
  rw [ee]
  field_simp
  ring

theorem UniformAngle.floor (h : UniformAngle L δ u) :
    Floor (cos δ) (sin δ) (uniform L) ((1-cos (2*u))/((L:ℝ)+2)) := by
  intro x
  rw [uniform_cost,history_norm,sum_add_distrib]
  field_simp
  linarith only [h.lower (fun i => x (i,false)) (fun i => x (i,true))]

#print axioms closing_gap
#print axioms reflect_cos
#print axioms reflect_sin
#print axioms UniformAngle.lower
#print axioms uniform_prices
#print axioms uniform_cost
#print axioms UniformAngle.floor
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {L : ℕ} {δ a u : ℝ}

noncomputable def arc (L : ℕ) (a u : ℝ) : History L
  | (t,false) => cos (bearing a u t)
  | (t,true) => sin (bearing a u t)

theorem half_angle (u : ℝ) : 1-cos (2*u)=2*sin u^2 := by
  rw [cos_two_mul']
  linarith only [sin_sq_add_cos_sq u]

theorem chord (a u : ℝ) :
    (cos a-cos (a+2*u))^2+(sin (a+2*u)-sin a)^2=4*sin u^2 := by
  have hh : cos a*cos (a+2*u)+sin a*sin (a+2*u)=cos (2*u) := by
    rw [←cos_sub,show a-(a+2*u)=-(2*u) by ring,cos_neg]
  linarith only [hh,sin_sq_add_cos_sq a,sin_sq_add_cos_sq (a+2*u),half_angle u]

theorem arc_size (L : ℕ) (a u : ℝ) :
    arc L a u ⬝ᵥ arc L a u=(L:ℝ)+1 := by
  rw [history_norm]
  have he (i : Times L) : (arc L a u (i,false))^2+(arc L a u (i,true))^2=1 := by
    simp only [arc,add_comm (cos _^2),sin_sq_add_cos_sq]
  simp [he,Times]

theorem arc_step (a u : ℝ) (w : Kind L → ℝ) (j : Fin L) :
    edgePrice w (arc L a u) j=w (.inr j)*(2*sin u^2) := by
  simp only [edgePrice,arc,bearing_step,chord]
  ring

theorem arc_price (h : δ=2*a+2*(L:ℝ)*u) (w : Kind L → ℝ) :
    clock (cos δ) (sin δ) w (arc L a u)=
      (w (.inl false)+w (.inl true))*sin a^2+(∑ j : Fin L,w (.inr j))*(2*sin u^2) := by
  have hh : a+2*(L:ℝ)*u=δ-a := by rw [h];ring
  simp only [clock,arc_step,arc,bearing_start,bearing_end,hh,closing_gap,←sum_mul]
  ring

theorem Prices.split {w : Kind L → ℝ} (hw : Prices w) :
    w (.inl false)+w (.inl true)+(∑ j : Fin L,w (.inr j))=1 := by
  have e := hw.total
  rwa [Fintype.sum_sum_type,Fintype.sum_bool,add_comm (w (.inl true))] at e

theorem history_cap {w : Kind L → ℝ} {r : ℝ} (hw : Prices w)
    (hr : Floor (cos δ) (sin δ) w r)
    (h : δ=2*a+2*(L:ℝ)*u) :
    r*((L:ℝ)+1)≤2*sin u^2+
      (w (.inl false)+w (.inl true))*(sin a^2-2*sin u^2) := by
  have e := hr (arc L a u)
  rw [arc_size,arc_price h] at e
  linarith only [e,congrArg (fun z => z*(2*sin u^2)) hw.split]

theorem uniform_exact (h : UniformAngle L δ u) {r : ℝ}
    (hr : Floor (cos δ) (sin δ) (uniform L) r) :
    r≤(1-cos (2*u))/((L:ℝ)+2) := by
  have e := history_cap (uniform_prices L) hr (a:=u) (u:=u) (by rw [h.total];ring)
  unfold uniform at e
  rw [half_angle]
  field_simp at e ⊢
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)+1 by positivity)
  linarith only [e]

#print axioms half_angle
#print axioms chord
#print axioms arc_size
#print axioms arc_step
#print axioms arc_price
#print axioms Prices.split
#print axioms history_cap
#print axioms uniform_exact
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {δ a u v : ℝ}

theorem root_gt : 1414213562/1000000000 < √(2:ℝ) := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2),sqrt_nonneg (2:ℝ)]

theorem root_lt : √(2:ℝ) < 1414213563/1000000000 := by
  nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤2)]

structure Balanced (L : ℕ) (δ a u : ℝ) : Prop where
  start : 0<a
  step : 0<u
  top : a≤π/4
  upper : u≤π/4
  total : δ=2*a+2*(L:ℝ)*u
  tie : sin a=√2*sin u

theorem UniformAngle.max_step (h : UniformAngle L δ v) : v≤π/4 := by
  linarith [h.total,h.bound,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) h.pos.le]

theorem exists_balanced (h : UniformAngle L δ v) :
    ∃ a u, Balanced L δ a u := by
  have hv := h.pos
  have cv : δ/2-(L:ℝ)*v=v := by rw [h.total];ring
  have eu := h.max_step
  have sl : 0<sin v := sin_pos_of_pos_of_lt_pi hv (by linarith [pi_pos])
  let f : ℝ → ℝ := fun x => sin (δ/2-(L:ℝ)*x)-√2*sin x
  have hc : Continuous f := by unfold f;fun_prop
  have hl : f v<0 := by
    dsimp [f]
    rw [cv]
    linarith [mul_pos (show 0<√(2:ℝ)-1 by linarith [root_gt]) sl]
  have h0 : 0<f 0 := by
    have he : 0<δ := by rw [h.total];positivity
    simp only [f,mul_zero,sub_zero,sin_zero]
    exact sin_pos_of_pos_of_lt_pi (by positivity) (by linarith [h.bound,pi_pos])
  obtain ⟨u,⟨hu,hu'⟩,hz⟩ := intermediate_value_Icc' hv.le hc.continuousOn
    (show (0:ℝ) ∈ Set.Icc (f v) (f 0) from ⟨hl.le,h0.le⟩)
  have hpos : 0<u := hu.lt_of_ne (by rintro rfl;linarith)
  have ha : 0<δ/2-(L:ℝ)*u := by
    linarith [mul_le_mul_of_nonneg_left hu' (Nat.cast_nonneg (α:=ℝ) L)]
  refine ⟨δ/2-(L:ℝ)*u,u,ha,hpos,?_,hu'.trans eu,by ring,sub_eq_zero.mp hz⟩
  linarith [h.bound,mul_nonneg (Nat.cast_nonneg (α:=ℝ) L) hu]

theorem Balanced.squares (h : Balanced L δ a u) : sin a^2=2*sin u^2 := by
  rw [h.tie,mul_pow,sq_sqrt (by norm_num)]

theorem Balanced.cap (h : Balanced L δ a u) {w : Kind L → ℝ} {r : ℝ}
    (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r*((L:ℝ)+1)≤2*sin u^2 := by
  have he := history_cap hw hr h.total
  rwa [h.squares,sub_self,mul_zero,add_zero] at he

#print axioms root_gt
#print axioms root_lt
#print axioms UniformAngle.max_step
#print axioms exists_balanced
#print axioms Balanced.squares
#print axioms Balanced.cap
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {δ a u v : ℝ}

theorem Balanced.jensen (h : Balanced L δ a u) (hv : UniformAngle L δ v) :
    ((L:ℝ)+√2)*sin u ≤ ((L:ℝ)+1)*sin v := by
  have h1 : 0 < (L:ℝ)+1 := by positivity
  have he : (1/((L:ℝ)+1))+(L:ℝ)/((L:ℝ)+1)=1 := by field_simp;ring
  have hc := strictConcaveOn_sin_Icc.concaveOn.2
    (show a∈Set.Icc 0 π from ⟨h.start.le,by linarith [h.top,pi_pos]⟩)
    (show u∈Set.Icc 0 π from ⟨h.step.le,by linarith [h.upper,pi_pos]⟩)
    (by positivity : 0≤1/((L:ℝ)+1)) (by positivity) he
  have ht : (1/((L:ℝ)+1))*a+((L:ℝ)/((L:ℝ)+1))*u=v := by
    field_simp
    linarith only [h.total,hv.total]
  simp only [smul_eq_mul,ht,h.tie] at hc
  field_simp at hc
  linarith only [hc]

noncomputable def gain (L : ℕ) :=
  ((L:ℝ)+1)*((L:ℝ)+2)/((L:ℝ)+√2)^2

noncomputable def baseline (L : ℕ) (δ : ℝ) :=
  (1-cos (δ/((L:ℝ)+1)))/((L:ℝ)+2)

theorem UniformAngle.base (h : UniformAngle L δ v) :
    baseline L δ=(1-cos (2*v))/((L:ℝ)+2) := by
  have e : δ/((L:ℝ)+1)=2*v := by rw [h.total];field_simp
  rw [baseline,e]

theorem baseline_pos (L : ℕ) (hp : 0<δ) (hb : δ≤π/2) : 0<baseline L δ := by
  have h := UniformAngle.standard L hp hb
  have hs := sin_pos_of_pos_of_lt_pi h.pos (by linarith [h.max_step,pi_pos])
  rw [h.base,half_angle]
  positivity

theorem Balanced.ratio (h : Balanced L δ a u) (hv : UniformAngle L δ v)
    {w : Kind L → ℝ} {r : ℝ} (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r ≤ gain L * baseline L δ := by
  have he := h.cap hw hr
  have hs := sin_pos_of_pos_of_lt_pi h.step (by linarith [h.upper,pi_pos])
  have hj := pow_le_pow_left₀ (show 0≤((L:ℝ)+√2)*sin u by positivity) (h.jensen hv) 2
  rw [hv.base,half_angle,gain]
  field_simp
  apply le_of_mul_le_mul_right _ (show 0 < (L:ℝ)+1 by positivity)
  linarith only [hj,mul_le_mul_of_nonneg_right he (sq_nonneg ((L:ℝ)+√2))]

theorem price_comparison (hp : 0<δ) (hb : δ≤π/2)
    {w : Kind L → ℝ} {r : ℝ} (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r ≤ gain L * baseline L δ := by
  have hv := UniformAngle.standard L hp hb
  obtain ⟨a,u,h⟩ := exists_balanced hv
  exact h.ratio hv hw hr

theorem equal_price_value (L : ℕ) (hp : 0<δ) (hb : δ≤π/2) :
    Prices (uniform L) ∧ Floor (cos δ) (sin δ) (uniform L) (baseline L δ) ∧
    ∀ r,Floor (cos δ) (sin δ) (uniform L) r → r ≤ baseline L δ := by
  have hv := UniformAngle.standard L hp hb
  rw [hv.base]
  exact ⟨uniform_prices L,hv.floor,fun _ h => uniform_exact hv h⟩

#print axioms Balanced.jensen
#print axioms UniformAngle.base
#print axioms baseline_pos
#print axioms Balanced.ratio
#print axioms price_comparison
#print axioms equal_price_value
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {δ : ℝ}

theorem gain_formula (L : ℕ) :
    (18-12*√2)*((L:ℝ)+√2)^2-((L:ℝ)+1)*((L:ℝ)+2)=
      (17-12*√2)*((L:ℝ)-1)*((L:ℝ)-2) := by
  linear_combination (18-12*√2-24*(L:ℝ)) * sq_sqrt (by norm_num : 0≤(2:ℝ))

theorem all_gain (L : ℕ) : gain L≤18-12*√2 := by
  have hm : 0≤((L:ℝ)-1)*((L:ℝ)-2) := by
    by_cases h : L≤1
    · have e : (L:ℝ)≤1 := by exact_mod_cast h
      exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    have e : 2≤(L:ℝ) := by exact_mod_cast Nat.lt_of_not_ge h
    exact mul_nonneg (by linarith) (by linarith)
  rw [gain,div_le_iff₀ (by positivity),←sub_nonneg,gain_formula,mul_assoc]
  exact mul_nonneg (by linarith [root_lt]) hm

theorem long_gain (hL : 4≤L) : gain L<128/125 := by
  have he : 4≤(L:ℝ) := by exact_mod_cast hL
  have ht : 0≤(256*√2-351)*((L:ℝ)-4) :=
    mul_nonneg (by linarith [root_gt]) (by linarith)
  rw [gain,div_lt_iff₀ (by positivity)]
  linarith only [ht,sq_nonneg ((L:ℝ)-4),sq_sqrt (by norm_num : 0≤(2:ℝ)),root_gt]

theorem ratio_bound (hp : 0<δ) (hb : δ≤π/2)
    {w : Kind L → ℝ} {r : ℝ} (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r ≤ (18-12*√2) * baseline L δ :=
  (price_comparison hp hb hw hr).trans
    (mul_le_mul_of_nonneg_right (all_gain L) (baseline_pos L hp hb).le)

theorem ratio_long (hL : 4≤L) (hp : 0<δ) (hb : δ≤π/2)
    {w : Kind L → ℝ} {r : ℝ} (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r < (128/125) * baseline L δ :=
  (price_comparison hp hb hw hr).trans_lt
    (mul_lt_mul_of_pos_right (long_gain hL) (baseline_pos L hp hb))

#print axioms gain_formula
#print axioms all_gain
#print axioms long_gain
#print axioms ratio_bound
#print axioms ratio_long
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {δ u a : ℝ}

theorem Balanced.longer (h : Balanced L δ a u) : √2*u<a := by
  have hp : 0<√(2:ℝ) := by positivity
  have hc : (1:ℝ)<√(2:ℝ) := by linarith [root_gt]
  have hl : 0<1-1/√(2:ℝ) := sub_pos.mpr ((div_lt_iff₀ hp).mpr (by linarith))
  have he := strictConcaveOn_sin_Icc.2
    (show a∈Set.Icc 0 π from ⟨h.start.le,by linarith [h.top,pi_pos]⟩)
    (show (0:ℝ)∈Set.Icc 0 π from ⟨le_rfl,pi_pos.le⟩) h.start.ne'
    (by positivity : 0<1/√(2:ℝ)) hl (by ring)
  simp only [smul_eq_mul,h.tie,sin_zero,mul_zero,add_zero,one_div,inv_mul_cancel_left₀ hp.ne'] at he
  by_contra! hx
  have hd : a/√2≤u := by rw [div_le_iff₀ hp,mul_comm];exact hx
  rw [←div_eq_inv_mul] at he
  have hf := sin_le_sin_of_le_of_le_pi_div_two
    (show -(π/2)≤a/√2 by have := h.start;have := pi_pos;exact le_trans (by linarith) (by positivity : 0≤a/√2))
    (by linarith [h.upper,pi_pos]) hd
  exact (not_lt_of_ge hf) he

noncomputable def original (L : ℕ) (δ : ℝ) := (1-cos (δ/((L:ℝ)+√2)))/((L:ℝ)+1)

theorem Balanced.strict (h : Balanced L δ a u) (hb : δ≤π/2)
    {w : Kind L → ℝ} {r : ℝ} (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r < original L δ := by
  let z := δ/(2*((L:ℝ)+√2))
  have hp : 0<2*((L:ℝ)+√2) := by positivity
  have hz : u<z := (lt_div_iff₀ hp).mpr (by linarith [h.total,h.longer])
  have hl : z≤π/2 := by
    apply (div_le_iff₀ hp).mpr
    linarith [mul_pos pi_pos (show 0<√(2:ℝ)-1 by linarith [root_gt]),
      mul_nonneg pi_pos.le (Nat.cast_nonneg (α:=ℝ) L),pi_pos]
  have hs := sin_lt_sin_of_lt_of_le_pi_div_two
    (show -(π/2)≤u by linarith [h.step,pi_pos]) hl hz
  have he : δ/((L:ℝ)+√2)=2*z := by dsimp [z];field_simp
  rw [original,he,half_angle,lt_div_iff₀ (by positivity)]
  exact (h.cap hw hr).trans_lt (mul_lt_mul_of_pos_left
    (pow_lt_pow_left₀ hs (sin_pos_of_pos_of_lt_pi h.step (by linarith [h.upper,pi_pos])).le
      (by decide)) (by norm_num))

theorem finite_strict (hp : 0<δ) (hb : δ≤π/2)
    {w : Kind L → ℝ} {r : ℝ} (hw : Prices w) (hr : Floor (cos δ) (sin δ) w r) :
    r < original L δ := by
  obtain ⟨a,u,h⟩ := exists_balanced (UniformAngle.standard L hp hb)
  exact h.strict hb hw hr

#print axioms Balanced.longer
#print axioms Balanced.strict
#print axioms finite_strict
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {L : ℕ} {w : Kind L → ℝ} {r : ℝ}

noncomputable def combine (x y : Times L → ℝ) : History L
  | (j,false) => x j
  | (j,true) => y j

theorem row_trial (hw : Prices w) (hr : Floor 0 1 w r)
    {x y : Times L → ℝ} (ha : y 0=1) (hb : x (Fin.last L)=1)
    (hj : ∀ j : Fin L,(x j.castSucc-x j.succ)^2+(y j.succ-y j.castSucc)^2=2) :
    r*∑ t : Times L,(x t^2+y t^2) ≤ 1 := by
  have he : ∀ j : Fin L,edgePrice w (combine x y) j=w (.inr j) := by
    intro j
    simp only [edgePrice,combine,hj];ring
  have h := hr (combine x y)
  rw [history_norm,clock] at h
  simp only [he,combine,ha,hb,zero_mul,sub_zero,one_pow,mul_one,hw.split] at h
  exact h

noncomputable def stepOne (p q : ℝ) : Kind 1 → ℝ
  | .inl _ => p
  | .inr _ => q

theorem first_upper {v : Kind 1 → ℝ} (hw : Prices v) (hr : Floor 0 1 v r) :
    r≤1/10 := by
  have e := row_trial hw hr (x:=![2,1]) (y:=![1,2]) rfl rfl (by intro j;fin_cases j;norm_num)
  rw [Fin.sum_univ_two] at e
  change r*((2^2+1^2)+(1^2+2^2))≤1 at e
  linarith

theorem first_lower : Prices (stepOne (3/10) (2/5)) ∧ Floor 0 1 (stepOne (3/10) (2/5)) (1/10) := by
  constructor
  · constructor
    · rintro (i|j) <;> norm_num [stepOne]
    rw [Fintype.sum_sum_type,Fintype.sum_bool]
    norm_num [stepOne]
  intro x
  rw [history_norm,Fin.sum_univ_two,clock,Fin.sum_univ_one]
  change (1/10)*((x (0,false)^2+x (0,true)^2)+(x (1,false)^2+x (1,true)^2)) ≤
    3/10*x (0,true)^2+3/10*(1*x (1,false)-0*x (1,true))^2+(2/5)/2*
      ((x (0,false)-x (1,false))^2+(x (1,true)-x (0,true))^2)
  linarith only [sq_nonneg (2*x (0,true)-x (1,true)),sq_nonneg (2*x (1,false)-x (0,false))]

theorem one_bound {v : Kind 1 → ℝ} (hw : Prices v) (hr : Floor 0 1 v r) :
    r < (41/40)*baseline 1 (π/2) := by
  unfold baseline
  norm_num
  rw [show π/2/2=π/4 by ring,cos_pi_div_four]
  linarith only [first_upper hw hr,root_lt]

theorem third_upper {v : Kind 3 → ℝ} (hw : Prices v) (hr : Floor 0 1 v r) :
    r < (41/40)*baseline 3 (π/2) := by
  let a : ℝ := (1+2*(127/627)-(127/627)^2)/(1+(127/627)^2)
  let b : ℝ := (1-2*(127/627)-(127/627)^2)/(1+(127/627)^2)
  have e := row_trial hw hr (x:=![2+a+b,2+a,1+a,1]) (y:=![1,1+a,2+a,2+a+b]) rfl rfl
    (by intro j;fin_cases j <;> norm_num [a,b])
  rw [Fin.sum_univ_four] at e
  norm_num [a,b] at e
  have h : √(2+√(2:ℝ))<184776/100000 := by
    nlinarith only [sq_sqrt (by positivity : 0≤2+√(2:ℝ)),root_lt]
  rw [baseline,show π/2/((3:ℕ)+1:ℝ)=π/8 by norm_num;ring,cos_pi_div_eight]
  norm_num
  linarith only [e,h]

#print axioms row_trial
#print axioms first_upper
#print axioms first_lower
#print axioms one_bound
#print axioms third_upper
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {p w y z : ℝ}

structure TwoStep (p w y z : ℝ) : Prop where
  middle : 0<y
  last : 0<z
  pos : 0<w
  start : p=1+y+z
  first : w*(y-1)=2*(y+z)
  second : w*(z-y)=2*z
  unit : (y-1)^2+(z-y)^2=2

theorem TwoStep.p_pos (h : TwoStep p w y z) : 0<p := by
  linarith [h.middle,h.last,h.start]

theorem TwoStep.total (h : TwoStep p w y z) : p+w=1+y^2+z^2 := by
  linear_combination h.start + ((y-1)/2)*h.first + ((z-y)/2)*h.second - (w/2)*h.unit

theorem TwoStep.ground (h : TwoStep p w y z) (u v t : ℝ) :
    u^2+v^2+t^2 ≤ p*u^2+w/2*((u-v)^2+(v-t)^2) := by
  have hm := h.middle
  have hl := h.last
  have hw := h.pos
  apply le_of_mul_le_mul_left _ (mul_pos hm hl)
  have h1 := mul_nonneg (mul_nonneg hw.le hl.le) (sq_nonneg (y*u-v))
  have h2 := mul_nonneg hw.le (sq_nonneg (z*v-y*t))
  have h0 : 2*(y*z)*(p*u^2+w/2*((u-v)^2+(v-t)^2)-(u^2+v^2+t^2)) =
      w*z*(y*u-v)^2+w*(z*v-y*t)^2 := by
    linear_combination (2*y*z*u^2)*h.start+(z*v^2-y*z*u^2)*h.first+
      (y*t^2-z*v^2)*h.second
  linarith only [h0,h1,h2]

noncomputable def stepTwo (p w : ℝ) : Kind 2 → ℝ
  | .inl _ => p/(2*(p+w))
  | .inr _ => w/(2*(p+w))

theorem TwoStep.prices (h : TwoStep p w y z) : Prices (stepTwo p w) := by
  have hp := h.p_pos
  have hw := h.pos
  constructor
  · rintro (i|j) <;> simp only [stepTwo] <;> positivity
  rw [Fintype.sum_sum_type,Fintype.sum_bool,Fin.sum_univ_two]
  simp only [stepTwo]
  field_simp
  ring

theorem TwoStep.floor (h : TwoStep p w y z) : Floor 0 1 (stepTwo p w) (1/(2*(p+w))) := by
  intro x
  rw [history_norm,Fin.sum_univ_three,clock,Fin.sum_univ_two]
  let a := fun i : Times 2 => x (i,false)
  let b := fun i : Times 2 => x (i,true)
  change (1/(2*(p+w)))*((a 0^2+b 0^2)+(a 1^2+b 1^2)+(a 2^2+b 2^2)) ≤
    p/(2*(p+w))*b 0^2+p/(2*(p+w))*(1*a 2-0*b 2)^2+
    (w/(2*(p+w))/2*((a 0-a 1)^2+(b 1-b 0)^2)+w/(2*(p+w))/2*((a 1-a 2)^2+(b 2-b 1)^2))
  have hp := h.p_pos
  have hw := h.pos
  field_simp
  linarith only [h.ground (a 2) (a 1) (a 0),h.ground (b 0) (b 1) (b 2)]

theorem TwoStep.upper (h : TwoStep p w y z) {v : Kind 2 → ℝ} {r : ℝ}
    (hv : Prices v) (hr : Floor 0 1 v r) : r≤1/(2*(p+w)) := by
  have e := row_trial hv hr (x:=![z,y,1]) (y:=![1,y,z]) rfl rfl
    (by intro j;fin_cases j <;> norm_num <;> linarith [h.unit])
  rw [Fin.sum_univ_three] at e
  norm_num at e
  rw [le_div_iff₀ (mul_pos (by norm_num : (0:ℝ)<2) (add_pos h.p_pos h.pos)),h.total]
  linarith only [e]

#print axioms TwoStep.p_pos
#print axioms TwoStep.total
#print axioms TwoStep.ground
#print axioms TwoStep.prices
#print axioms TwoStep.floor
#print axioms TwoStep.upper
end ClockPrices

namespace ClockPrices
open Finset

open Real

noncomputable def poly (t : ℝ) := t^3-3*t^2-7*t+1
noncomputable def mid (t : ℝ) := (2+2*t)/(1+t^2)
noncomputable def tip (t : ℝ) := (3-t^2)/(1+t^2)
noncomputable def startPrice (t : ℝ) := 1+mid t+tip t
noncomputable def stepPrice (t : ℝ) := 2*tip t/(tip t-mid t)

theorem cube_root :
    ∃ t : ℝ,0.1353591133045969741 ≤ t ∧ t ≤ 0.1353591133045969742 ∧ poly t=0 := by
  have hc : Continuous poly := by unfold poly;fun_prop
  obtain ⟨t,⟨hl,hu⟩,he⟩ := intermediate_value_Icc'
    (show (0.1353591133045969741:ℝ)≤0.1353591133045969742 by norm_num)
    hc.continuousOn (show (0:ℝ) ∈ Set.Icc _ _ from ⟨by norm_num [poly],by norm_num [poly]⟩)
  exact ⟨t,hl,hu,he⟩

theorem cubic_unique {t u : ℝ} (ht : 0≤t) (ht' : t≤1/5) (hu : 0≤u) (hu' : u≤1/5)
    (he : poly t=0) (hf : poly u=0) : t=u := by
  have hh : t^2+t*u+u^2-3*(t+u)-7<0 := by
    nlinarith [mul_le_mul ht' hu' hu (by norm_num : (0:ℝ)≤1/5)]
  have hz : (t-u)*(t^2+t*u+u^2-3*(t+u)-7)=0 := by
    unfold poly at he hf
    linear_combination he-hf
  exact sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right hh.ne)

theorem cubic_prices {t : ℝ} (ht : 0≤t) (hu : t≤1/5) (he : poly t=0) :
    TwoStep (startPrice t) (stepPrice t) (mid t) (tip t) := by
  have hp : 0<mid t := by unfold mid;positivity
  have hq : 0<tip t-mid t := by
    unfold tip mid
    rw [←sub_div]
    exact div_pos (by nlinarith) (by positivity)
  have hz : 0<tip t := by linarith
  refine ⟨hp,hz,div_pos (by positivity) hq,rfl,?_,?_,?_⟩
  · rw [stepPrice,div_mul_eq_mul_div,div_eq_iff hq.ne']
    unfold mid tip
    unfold poly at he
    field_simp
    linear_combination -2*he
  · rw [stepPrice,div_mul_cancel₀ _ hq.ne']
  unfold mid tip
  field_simp
  ring

#print axioms cube_root
#print axioms cubic_unique
#print axioms cubic_prices
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {t y z : ℝ}

theorem coordinates (hl : 0.1353591133045969741 ≤ t) (hu : t ≤ 0.1353591133045969742) :
    2.2298624864382149575≤mid t ∧ mid t≤2.2298624864382149578 ∧
    2.9280302774827542855≤tip t ∧ tip t≤2.9280302774827542857 := by
  have a := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤0.1353591133045969741) hl 2
  have b := pow_le_pow_left₀ (show 0≤t by linarith) hu 2
  have h : 0<1+t^2 := by positivity
  simp only [mid,tip,le_div_iff₀ h,div_le_iff₀ h]
  constructor
  · linarith only [hl,b]
  constructor
  · linarith only [hu,a]
  constructor
  · linarith only [b]
  linarith only [a]

theorem root_three :
    1.7320508075688772935 ≤ √(3:ℝ) ∧ √(3:ℝ) ≤ 1.7320508075688772936 := by
  have h := sq_sqrt (by norm_num : 0≤(3:ℝ))
  have p := sqrt_nonneg (3:ℝ)
  constructor <;> nlinarith

theorem two_base : baseline 2 (π/2)=(2-√3)/8 := by
  rw [baseline,show π/2/((2:ℕ)+1:ℝ)=π/6 by norm_num;ring,cos_pi_div_six]
  norm_num
  ring

theorem interval_two (hy : 0<y) (hz : 0<z)
    (hy0 : 2.2298624864382149575≤y) (hy1 : y≤2.2298624864382149578)
    (hz0 : 2.9280302774827542855≤z) (hz1 : z≤2.9280302774827542857) :
    1.026300321279587069 * baseline 2 (π/2) < 1/(2*(1+y^2+z^2)) ∧
    1/(2*(1+y^2+z^2)) < 1.026300321279587071 * baseline 2 (π/2) := by
  obtain ⟨hl,hh⟩ := root_three
  rw [two_base]
  have hs : 0<2-√(3:ℝ) := by linarith
  constructor
  · calc
      _ ≤ (1.026300321279587069:ℝ)*((2-1.7320508075688772935)/8) := by gcongr
      _ < 1/(2*(1+2.2298624864382149578^2+2.9280302774827542857^2)) := by norm_num
      _ ≤ _ := by gcongr
  calc
    _ ≤ (1:ℝ)/(2*(1+2.2298624864382149575^2+2.9280302774827542855^2)) := by gcongr
    _ < 1.026300321279587071*((2-1.7320508075688772936)/8) := by norm_num
    _ ≤ _ := by gcongr

#print axioms coordinates
#print axioms root_three
#print axioms two_base
#print axioms interval_two
end ClockPrices

namespace ClockPrices
open Finset

open Real

theorem two_result :
    ∃ (t R : ℝ) (v : Kind 2 → ℝ),0≤t ∧ t≤1/5 ∧ poly t=0 ∧
      R=1/(2*(startPrice t+stepPrice t)) ∧ v=stepTwo (startPrice t) (stepPrice t) ∧
      Prices v ∧ Floor 0 1 v R ∧
      (∀ (w : Kind 2 → ℝ) r,Prices w → Floor 0 1 w r → r≤R) ∧
      1.026300321279587069 * baseline 2 (π/2) < R ∧
      R < 1.026300321279587071 * baseline 2 (π/2) := by
  obtain ⟨t,hl,hu,he⟩ := cube_root
  have hp : 0≤t := by linarith
  have hb : t≤1/5 := by linarith
  have h := cubic_prices hp hb he
  refine ⟨t,_,_,hp,hb,he,rfl,rfl,h.prices,h.floor,fun _ _ => h.upper,?_⟩
  obtain ⟨h1,h2,h3,h4⟩ := coordinates hl hu
  rw [h.total]
  exact interval_two h.middle h.last h1 h2 h3 h4

theorem other_lengths {L : ℕ} (hl : 1≤L) (hn : L≠2)
    {v : Kind L → ℝ} {r : ℝ} (hv : Prices v) (hr : Floor 0 1 v r) :
    r < (41/40)*baseline L (π/2) := by
  by_cases he : 4≤L
  · have e : Floor (cos (π/2)) (sin (π/2)) v r := by simpa using hr
    refine (ratio_long he pi_div_two_pos le_rfl hv e).trans ?_
    exact mul_lt_mul_of_pos_right (by norm_num) (baseline_pos L pi_div_two_pos le_rfl)
  rcases (show L=1 ∨ L=3 by omega) with rfl|rfl
  · exact one_bound hv hr
  exact third_upper hv hr

theorem worst_length :
    ∃ (q : ℝ) (v : Kind 2 → ℝ),1.026300321279587069<q ∧ q<1.026300321279587071 ∧
      Prices v ∧ Floor 0 1 v (q*baseline 2 (π/2)) ∧
      ∀ (L : ℕ) (w : Kind L → ℝ) (r : ℝ),1≤L → Prices w → Floor 0 1 w r →
        r≤q*baseline L (π/2) ∧ (r=q*baseline L (π/2) → L=2) := by
  obtain ⟨t,R,v,_,_,_,_,_,hv,hr,hm,ha,hb⟩ := two_result
  have hp (L : ℕ) := baseline_pos L pi_div_two_pos le_rfl
  let q := R/baseline 2 (π/2)
  have he : q*baseline 2 (π/2)=R := div_mul_cancel₀ _ (hp _).ne'
  have hl : 1.026300321279587069<q := (lt_div_iff₀ (hp _)).mpr ha
  have hu : q<1.026300321279587071 := (div_lt_iff₀ (hp _)).mpr hb
  refine ⟨q,v,hl,hu,hv,he.symm ▸ hr,?_⟩
  intro L w r hn hw h
  by_cases h2 : L=2
  · subst L
    exact ⟨(hm w r hw h).trans_eq he.symm,fun _ => rfl⟩
  have ht := (other_lengths hn h2 hw h).trans
    (mul_lt_mul_of_pos_right (show 41/40<q by linarith [hl]) (hp L))
  exact ⟨ht.le,fun e => (ht.ne e).elim⟩

#print axioms two_result
#print axioms other_lengths
#print axioms worst_length
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {ι : Type} [Fintype ι] {L : ℕ} {p : ι → Kind L} {w : ι → ℝ} {r : ℝ}
  {F G : ι → (Times L → ℝ) → ℝ}

noncomputable def grouped (p : ι → Kind L) (w : ι → ℝ) (k : Kind L) :=
  ∑ i∈cell p k,w i

theorem grouped_prices (p : ι → Kind L) (h : Prices w) : Prices (grouped p w) :=
  ⟨fun _ => sum_nonneg fun _ _ => h.nn _,(sum_fiberwise univ p w).trans h.total⟩

noncomputable def rowPay (x y : Times L → ℝ) : Kind L → ℝ
  | .inl false => y 0^2
  | .inl true => x (Fin.last L)^2
  | .inr j => ((x j.castSucc-x j.succ)^2+(y j.succ-y j.castSucc)^2)/2

def Adjacent (p : ι → Kind L) (F G : ι → (Times L → ℝ) → ℝ) :=
  ∀ i x y,F i x+G i y ≤ rowPay x y (p i)

def FamilyFloor (F : ι → (Times L → ℝ) → ℝ) (w : ι → ℝ) (r : ℝ) :=
  ∀ x : Times L → ℝ,r*(∑ j,x j^2) ≤ ∑ i,w i*F i x

theorem row_total (p : ι → Kind L) (w : ι → ℝ) (x y : Times L → ℝ) :
    (∑ i,w i*rowPay x y (p i))=clock 0 1 (grouped p w) (combine x y) := by
  have he : (∑ i,w i*rowPay x y (p i)) = ∑ k,grouped p w k*rowPay x y k := by
    rw [←sum_fiberwise univ p]
    apply sum_congr rfl
    intro k _
    rw [grouped,sum_mul]
    apply sum_congr rfl
    intro j hj
    rw [in_cell.mp hj]
  rw [he,Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [rowPay,clock,combine,edgePrice,zero_mul,one_mul,sub_zero]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem adjacent_floor (ha : Adjacent p F G) (hw : Prices w)
    (h₁ : FamilyFloor F w r) (h₂ : FamilyFloor G w r) :
    Floor 0 1 (grouped p w) r := by
  intro z
  let x := fun i => z (i,false)
  let y := fun i => z (i,true)
  have hc : combine x y=z := by funext i;rcases i with ⟨i,_|_⟩ <;> rfl
  have e := add_le_add (h₁ x) (h₂ y)
  rw [←mul_add,←sum_add_distrib,←sum_add_distrib] at e
  rw [history_norm,←show clock 0 1 (grouped p w) (combine x y)=clock 0 1 (grouped p w) z
      from congrArg _ hc,←row_total]
  refine e.trans (sum_le_sum ?_)
  intro i _
  rw [←mul_add]
  exact mul_le_mul_of_nonneg_left (ha i x y) (hw.nn i)

theorem adjacent_cap (ha : Adjacent p F G) (hw : Prices w)
    (h₁ : FamilyFloor F w r) (h₂ : FamilyFloor G w r) :
    r<original L (π/2) := by
  apply finite_strict pi_div_two_pos le_rfl (grouped_prices p hw)
  simpa using adjacent_floor ha hw h₁ h₂

theorem adjacent_best (hl : 1≤L) (ha : Adjacent p F G) (hw : Prices w)
    (h₁ : FamilyFloor F w r) (h₂ : FamilyFloor G w r) :
    r < 1.026300321279587071 * baseline L (π/2) := by
  obtain ⟨q,_,_,hq,_,_,hm⟩ := worst_length
  exact (hm L _ r hl (grouped_prices p hw) (adjacent_floor ha hw h₁ h₂)).1.trans_lt
    (mul_lt_mul_of_pos_right hq (baseline_pos L pi_div_two_pos le_rfl))

#print axioms grouped_prices
#print axioms row_total
#print axioms adjacent_floor
#print axioms adjacent_cap
#print axioms adjacent_best
end ClockPrices

namespace ClockPrices
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}

noncomputable def err (P : E →ₗ[ℝ] E) (x : E) := ‖x-P x‖

structure Splits (P : E →ₗ[ℝ] E) : Prop where
  idem : ∀ x,P (P x)=P x
  pyth : ∀ x,‖P x‖^2+err P x^2=‖x‖^2

structure Separation (P Q : E →ₗ[ℝ] E) (c s : ℝ) : Prop where
  left : Splits P
  right : Splits Q
  cos : 0≤c
  sine : 0<s
  unit : c^2+s^2=1
  angle : ∀ x,Q x=x → ‖P x‖ ≤ c*‖x‖

theorem Splits.nearest (h : Splits P) {y : E} (hy : P y=y) (x : E) :
    err P x^2 ≤ ‖x-y‖^2 := by
  have e := h.pyth (x-y)
  rw [err,map_sub,hy,sub_sub_sub_cancel_right] at e
  exact (le_add_of_nonneg_left (sq_nonneg _)).trans_eq e

theorem err_diff (P : E →ₗ[ℝ] E) (x y : E) :
    |err P x-err P y| ≤ err P (x-y) := by
  unfold err
  rw [map_sub,show x-y-(P x-P y)=x-P x-(y-P y) by abel]
  exact abs_norm_sub_norm_le _ _

theorem Splits.dist (h : Splits P) (x y : E) :
    (‖P x‖-‖P y‖)^2+(err P x-err P y)^2≤‖x-y‖^2 := by
  rw [←h.pyth (x-y)]
  apply add_le_add
  · rw [map_sub,←sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_norm_sub_norm_le _ _) 2
  rw [←sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) (err_diff _ _ _) 2

theorem Separation.on_right (h : Separation P Q c s) (x : E) (hx : Q x=x) :
    s*‖P x‖≤c*err P x := by
  have he := pow_le_pow_left₀ (norm_nonneg _) (h.angle x hx) 2
  apply le_of_sq_le_sq _ (mul_nonneg h.cos (show 0≤err P x from norm_nonneg _))
  linarith only [he,congrArg (fun z => z*‖P x‖^2) h.unit,
    congrArg (fun z => c^2*z) (h.left.pyth x)]

theorem Separation.final (h : Separation P Q c s) (x : E) :
    s*‖P x‖-c*err P x≤err Q x := by
  have h0 := h.on_right (Q x) (h.right.idem _)
  have hb : s*‖P (x-Q x)‖+c*err P (x-Q x) ≤ err Q x := by
    apply le_of_sq_le_sq _ (show 0≤err Q x from norm_nonneg _)
    rw [show err Q x=‖x-Q x‖ from rfl,←h.left.pyth (x-Q x)]
    linarith only [sq_nonneg (c*‖P (x-Q x)‖-s*err P (x-Q x)),
      congrArg (fun z => z*(‖P (x-Q x)‖^2+err P (x-Q x)^2)) h.unit]
  have ha := norm_sub_norm_le (P x) (P (Q x))
  rw [←map_sub] at ha
  have hd := (neg_le_abs (err P x-err P (Q x))).trans (err_diff P x (Q x))
  linarith only [h0,hb,mul_le_mul_of_nonneg_left ha h.sine.le,
    mul_le_mul_of_nonneg_left hd h.cos]

#print axioms Splits.nearest
#print axioms err_diff
#print axioms Splits.dist
#print axioms Separation.on_right
#print axioms Separation.final
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}
  {L : ℕ} {w : Kind L → ℝ} {r : ℝ}

noncomputable def dataBill (P Q : E →ₗ[ℝ] E) (w : Kind L → ℝ) (x : Times L → E) :=
    w (.inl false)*err P (x 0)^2+w (.inl true)*err Q (x (Fin.last L))^2+
      ∑ j : Fin L,w (.inr j)/2*‖x j.castSucc-x j.succ‖^2

def DataFloor (P Q : E →ₗ[ℝ] E) (w : Kind L → ℝ) (r : ℝ) :=
    ∀ x : Times L → E,r*(∑ i,‖x i‖^2)≤dataBill P Q w x

noncomputable def shift (P Q : E →ₗ[ℝ] E) (c s : ℝ) (x : E) :=
    (err Q x+c*err P x-s*‖P x‖)/s

noncomputable def compress (P Q : E →ₗ[ℝ] E) (c s : ℝ) (x : Times L → E) :=
    combine (fun i => ‖P (x i)‖+shift P Q c s (x (Fin.last L))) (fun i => err P (x i))

theorem Separation.exact_end (h : Separation P Q c s) (x : E) :
    s*(‖P x‖+shift P Q c s x)-c*err P x=err Q x := by
  rw [shift,mul_add,mul_div_cancel₀ _ h.sine.ne']
  ring

theorem Separation.inflate (h : Separation P Q c s) (x : Times L → E) :
    (∑ i,‖x i‖^2) ≤ compress P Q c s x ⬝ᵥ compress P Q c s x := by
  have hs : 0≤shift P Q c s (x (Fin.last L)) :=
    div_nonneg (by linarith only [h.final (x (Fin.last L))]) h.sine.le
  rw [history_norm]
  apply sum_le_sum
  intro i _
  rw [←h.left.pyth (x i)]
  simp only [compress,combine]
  exact add_le_add_left (pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_right hs) 2) _

theorem Separation.compress_cost (h : Separation P Q c s) (hw : Prices w)
    (x : Times L → E) :
    clock c s w (compress P Q c s x) ≤ dataBill P Q w x := by
  simp only [clock,compress,combine,h.exact_end,dataBill]
  apply add_le_add (le_refl _)
  apply sum_le_sum
  intro j _
  simp only [edgePrice,combine,add_sub_add_right_eq_sub]
  refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (hw.nn _) (by norm_num))
  rw [show (err P (x j.succ)-err P (x j.castSucc))^2=
       (err P (x j.castSucc)-err P (x j.succ))^2 by ring]
  exact h.left.dist _ _

theorem Separation.lower (h : Separation P Q c s) (hw : Prices w)
    (hr : 0≤r) (ha : Floor c s w r) : DataFloor P Q w r := by
  intro x
  exact (mul_le_mul_of_nonneg_left (h.inflate x) hr).trans
    ((ha _).trans (h.compress_cost hw x))

theorem trivial_floor (P Q : E →ₗ[ℝ] E) (hw : Prices w) (hr : r≤0) : DataFloor P Q w r := by
  intro x
  refine (mul_nonpos_of_nonpos_of_nonneg hr (sum_nonneg fun _ _ => sq_nonneg _)).trans ?_
  exact add_nonneg (add_nonneg (mul_nonneg (hw.nn _) (sq_nonneg _))
    (mul_nonneg (hw.nn _) (sq_nonneg _))) (sum_nonneg fun _ _ =>
      mul_nonneg (div_nonneg (hw.nn _) (by norm_num)) (sq_nonneg _))

#print axioms Separation.exact_end
#print axioms Separation.inflate
#print axioms Separation.compress_cost
#print axioms Separation.lower
#print axioms trivial_floor
end ClockPrices

namespace ClockPrices
open Finset

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}

structure SpanPlane (P Q : E →ₗ[ℝ] E) (c s : ℝ) (p u : E) : Prop where
  normP : ‖p‖=1
  normU : ‖u‖=1
  keep : P p=p
  kill : P u=0
  accepts : Q (c • p+s • u)=c • p+s • u

structure PairAt (P Q : E →ₗ[ℝ] E) (c : ℝ) (p q : E) : Prop where
  normP : ‖p‖=1
  normQ : ‖q‖=1
  init : P p=p
  output : Q q=q
  link : P q=c • p

theorem PairAt.geometry (h : PairAt P Q c p q) (hs : Separation P Q c s) :
    err P q=s := by
  have e := hs.left.pyth q
  rw [h.link,norm_smul,Real.norm_eq_abs,abs_of_nonneg hs.cos,h.normP,h.normQ] at e
  have hp : 0≤err P q := norm_nonneg _
  nlinarith [hs.unit,hs.sine]

theorem PairAt.plane (h : PairAt P Q c p q) (hs : Separation P Q c s) :
    SpanPlane P Q c s p (s⁻¹ • (q-P q)) := by
  refine ⟨h.normP,?_,h.init,?_,?_⟩
  · rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hs.sine),
      show ‖q-P q‖=s from h.geometry hs,inv_mul_cancel₀ hs.sine.ne']
  · rw [map_smul,map_sub,hs.left.idem,sub_self,smul_zero]
  rw [smul_smul,mul_inv_cancel₀ hs.sine.ne',one_smul,←h.link,add_sub_cancel,h.output]

noncomputable def vec (p u : E) (a b : ℝ) := a • p+b • u

theorem vec_diff (p u : E) (a b x y : ℝ) :
    vec p u a b-vec p u x y=vec p u (a-x) (b-y) := by
  unfold vec
  rw [sub_smul,sub_smul]
  abel

theorem SpanPlane.project (h : SpanPlane P Q c s p u) (a b : ℝ) :
    P (vec p u a b)=a • p := by
  rw [vec,map_add,map_smul,map_smul,h.keep,h.kill,smul_zero,add_zero]

theorem SpanPlane.first (h : SpanPlane P Q c s p u) (a b : ℝ) :
    err P (vec p u a b)^2=b^2 := by
  rw [err,h.project,vec,add_sub_cancel_left,norm_smul,h.normU,mul_one,Real.norm_eq_abs,sq_abs]

theorem SpanPlane.norm (h : SpanPlane P Q c s p u) (hp : Splits P) (a b : ℝ) :
    ‖vec p u a b‖^2=a^2+b^2 := by
  rw [←hp.pyth,h.first,h.project,norm_smul,h.normP,mul_one,Real.norm_eq_abs,sq_abs]

theorem SpanPlane.last (h : SpanPlane P Q c s p u) (hp : Separation P Q c s) (a b : ℝ) :
    err Q (vec p u a b)^2≤(s*a-c*b)^2 := by
  let t := c*a+s*b
  have he : Q (vec p u (t*c) (t*s))=vec p u (t*c) (t*s) := by
    rw [vec,←smul_smul,←smul_smul,←smul_add,map_smul,h.accepts]
  refine (hp.right.nearest he _).trans_eq ?_
  rw [vec_diff,h.norm hp.left]
  dsimp [t]
  linear_combination ((c*a+s*b)^2-(a^2+b^2))*hp.unit

#print axioms PairAt.geometry
#print axioms PairAt.plane
#print axioms vec_diff
#print axioms SpanPlane.project
#print axioms SpanPlane.first
#print axioms SpanPlane.norm
#print axioms SpanPlane.last
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}
  {L : ℕ} {w : Kind L → ℝ} {r : ℝ}

noncomputable def embed (p u : E) (x : History L) (t : Times L) :=
  vec p u (x (t,false)) (x (t,true))

theorem SpanPlane.size (h : SpanPlane P Q c s p u) (hp : Splits P) (x : History L) :
    (∑ t,‖embed p u x t‖^2)=x ⬝ᵥ x := by
  simp only [embed,h.norm hp,history_norm]

theorem SpanPlane.cost (h : SpanPlane P Q c s p u) (hp : Separation P Q c s)
    (hw : Prices w) (x : History L) : dataBill P Q w (embed p u x)≤clock c s w x := by
  simp only [dataBill,embed,h.first,vec_diff,h.norm hp.left,clock,edgePrice]
  apply add_le_add
  · exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (h.last hp _ _) (hw.nn _))
  apply le_of_eq
  apply sum_congr rfl
  intro i _
  ring

theorem SpanPlane.upper (h : SpanPlane P Q c s p u) (hp : Separation P Q c s)
    (hw : Prices w) (hr : DataFloor P Q w r) : Floor c s w r := by
  intro x
  have e := hr (embed p u x)
  rw [h.size hp.left] at e
  exact e.trans (h.cost hp hw x)

theorem plane_iff (hp : Separation P Q c s) (h : PairAt P Q c p q)
    (hw : Prices w) : DataFloor P Q w r ↔ Floor c s w r := by
  refine ⟨(h.plane hp).upper hp hw,?_⟩
  intro hr
  rcases le_total 0 r with hn|hn
  · exact hp.lower hw hn hr
  exact trivial_floor _ _ hw hn

theorem data_optimum (hp : Separation P Q c s) (h : PairAt P Q c p q) (L : ℕ) :
    ∃ (a : ℝ) (v : Kind L → ℝ),0<a ∧ Prices v ∧ DataFloor P Q v a ∧
      (∀ (b : ℝ) (u : Kind L → ℝ),Prices u → DataFloor P Q u b → b≤a) ∧
      (∀ u,Prices u → DataFloor P Q u a → u=v) := by
  obtain ⟨x,v,hx,_,hv,hf,hm,hu⟩ := clock_optimum L hp.cos hp.sine
  refine ⟨_,v,inv_pos.mpr hx,hv,(plane_iff hp h hv).mpr hf,?_,?_⟩
  · exact fun b z hz hb => hm z b hz ((plane_iff hp h hz).mp hb)
  exact fun z hz hb => hu z hz ((plane_iff hp h hz).mp hb)

theorem orthogonal_best (hp : Separation P Q 0 1) (h : PairAt P Q 0 p q)
    (hl : 1≤L) (hw : Prices w) (hr : DataFloor P Q w r) :
    r < 1.026300321279587071 * baseline L (π/2) := by
  obtain ⟨t,_,_,ht,_,_,hm⟩ := worst_length
  exact (hm L w r hl hw ((plane_iff hp h hw).mp hr)).1.trans_lt
    (mul_lt_mul_of_pos_right ht (baseline_pos L pi_div_two_pos le_rfl))

#print axioms SpanPlane.size
#print axioms SpanPlane.cost
#print axioms SpanPlane.upper
#print axioms plane_iff
#print axioms data_optimum
#print axioms orthogonal_best
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}

def Occupied (P : E →ₗ[ℝ] E) := ∃ x,‖x‖=1 ∧ P x=x
def DisjointEnds (P Q : E →ₗ[ℝ] E) := ∀ x,P x=x → Q x=x → x=0

theorem Splits.under_one (h : Splits P) (hx : ‖q‖=1) (hn : P q≠q) :
    ‖P q‖<1 := by
  have he : 0<err P q := norm_pos_iff.mpr (sub_ne_zero.mpr (Ne.symm hn))
  have e := h.pyth q
  rw [hx] at e
  nlinarith [norm_nonneg (P q)]

theorem extend_sphere (P Q : E →ₗ[ℝ] E) (c : ℝ)
    (h : ∀ x,‖x‖=1 → Q x=x → ‖P x‖≤c) (x : E) (hx : Q x=x) :
    ‖P x‖≤c*‖x‖ := by
  by_cases hn : x=0
  · simp [hn]
  have hp := norm_pos_iff.mpr hn
  have he := h (‖x‖⁻¹ • x) (by rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ hp.ne'])
    (by rw [map_smul,hx])
  rwa [map_smul,norm_smul_of_nonneg (by positivity),inv_mul_le_iff₀ hp,mul_comm ‖x‖] at he

theorem attain [FiniteDimensional ℝ E] (P : E →ₗ[ℝ] E) (hq : Occupied Q) :
    ∃ q,‖q‖=1 ∧ Q q=q ∧ ∀ x,Q x=x → ‖P x‖ ≤ ‖P q‖*‖x‖ := by
  let : ProperSpace E := FiniteDimensional.proper_real E
  let S := {x : E | ‖x‖=1 ∧ Q x=x}
  have hc : IsCompact S := by
    have he : S=Metric.sphere (0:E) 1 ∩ {x | Q x=x} := by
      ext x
      simp [S]
    rw [he]
    exact (isCompact_sphere _ _).inter_right (isClosed_eq Q.continuous_of_finiteDimensional continuous_id)
  obtain ⟨v,hv,hm⟩ := hc.exists_isMaxOn (show S.Nonempty from hq)
    P.continuous_of_finiteDimensional.norm.continuousOn
  exact ⟨v,hv.1,hv.2,extend_sphere P Q _ (fun _ hn ho => hm ⟨hn,ho⟩)⟩

theorem pair_at_overlap (hp : Splits P) (ha : Occupied P) (hq : ‖q‖=1) (hf : Q q=q) :
    ∃ p,PairAt P Q ‖P q‖ p q := by
  by_cases h0 : P q=0
  · obtain ⟨p,hn,he⟩ := ha
    exact ⟨p,hn,hq,he,hf,by simp [h0]⟩
  have he := norm_pos_iff.mpr h0
  refine ⟨‖P q‖⁻¹ • P q,?_,hq,?_,hf,?_⟩
  · rw [norm_smul_of_nonneg (by positivity),inv_mul_cancel₀ he.ne']
  · rw [map_smul,hp.idem]
  rw [smul_smul,mul_inv_cancel₀ he.ne',one_smul]

theorem principal [FiniteDimensional ℝ E] (hp : Splits P) (hq : Splits Q)
    (ha : Occupied P) (hb : Occupied Q) (hd : DisjointEnds P Q) :
    ∃ (δ : ℝ) (p q : E),0<δ ∧ δ≤π/2 ∧
      Separation P Q (cos δ) (sin δ) ∧ PairAt P Q (cos δ) p q := by
  obtain ⟨v,hn,hv,hm⟩ := attain P hb
  have h1 := hp.under_one hn (by
    intro he
    have e := hd _ he hv
    simp [e] at hn)
  have h2 := arccos_pos.mpr h1
  have h3 := arccos_le_pi_div_two.mpr (norm_nonneg (P v))
  have hc := cos_arccos (show -1≤‖P v‖ by linarith [norm_nonneg (P v)]) h1.le
  obtain ⟨u,he⟩ := pair_at_overlap hp ha hn hv
  refine ⟨_,u,v,h2,h3,⟨hp,hq,angle_cos h2 h3,angle_sin h2 h3,?_,?_⟩,?_⟩
  · rw [add_comm,sin_sq_add_cos_sq]
  · rwa [hc]
  rwa [hc]

#print axioms Splits.under_one
#print axioms extend_sphere
#print axioms attain
#print axioms pair_at_overlap
#print axioms principal
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}
  {L : ℕ} {w : Kind L → ℝ} {r : ℝ}

theorem shared_floor (hd : ¬ DisjointEnds P Q) (hw : Prices w) :
    DataFloor P Q w r ↔ r≤0 := by
  refine ⟨?_,trivial_floor P Q hw⟩
  intro h
  unfold DisjointEnds at hd
  push Not at hd
  obtain ⟨x,hp,hq,hx⟩ := hd
  have he := h (fun _ => x)
  have h0 : dataBill P Q w (fun _ => x)=0 := by simp [dataBill,err,hp,hq]
  rw [h0] at he
  exact nonpos_of_mul_nonpos_left he (sum_pos
    (fun _ _ => sq_pos_of_pos (norm_pos_iff.mpr hx)) univ_nonempty)

theorem physical_comparison (hp : Separation P Q (cos c) (sin c))
    (h : PairAt P Q (cos c) p q) (ha : 0<c) (hb : c≤π/2) (L : ℕ) :
    DataFloor P Q (uniform L) (baseline L c) ∧
    (∀ t,DataFloor P Q (uniform L) t → t≤baseline L c) ∧
    (∀ (v : Kind L → ℝ) t,Prices v → DataFloor P Q v t → t≤gain L*baseline L c) := by
  have h1 := equal_price_value L ha hb
  have he (t : ℝ) := plane_iff (r:=t) hp h h1.1
  exact ⟨(he _).mpr h1.2.1,fun _ h0 => h1.2.2 _ ((he _).mp h0),
    fun _ _ hv ht => price_comparison ha hb hv ((plane_iff hp h hv).mp ht)⟩

theorem finite_model [FiniteDimensional ℝ E] (hp : Splits P) (hq : Splits Q)
    (ha : Occupied P) (hb : Occupied Q) (hd : DisjointEnds P Q) (L : ℕ) :
    ∃ (δ R : ℝ) (v : Kind L → ℝ),0<δ ∧ δ≤π/2 ∧
      (∀ x,Q x=x → ‖P x‖ ≤ cos δ*‖x‖) ∧
      (∃ x,Q x=x ∧ ‖x‖=1 ∧ ‖P x‖=cos δ) ∧
      DataFloor P Q (uniform L) (baseline L δ) ∧
      (∀ t,DataFloor P Q (uniform L) t → t≤baseline L δ) ∧
      0<R ∧ Prices v ∧ DataFloor P Q v R ∧
      (∀ (w : Kind L → ℝ) t,Prices w → DataFloor P Q w t → t≤R) ∧
      (∀ w,Prices w → DataFloor P Q w R → w=v) ∧ R≤gain L*baseline L δ := by
  obtain ⟨δ,p,q,h0,h1,g,h⟩ := principal hp hq ha hb hd
  obtain ⟨a,b,d⟩ := physical_comparison g h h0 h1 L
  obtain ⟨R,v,hR,hv,hf,hm,hu⟩ := data_optimum g h L
  refine ⟨δ,R,v,h0,h1,g.angle,⟨q,h.output,h.normQ,?_⟩,a,b,hR,hv,hf,?_,hu,d v R hv hf⟩
  · rw [h.link,norm_smul_of_nonneg g.cos,h.normP,mul_one]
  exact fun w t => hm t w

#print axioms shared_floor
#print axioms physical_comparison
#print axioms finite_model
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {c s : ℝ}

theorem chain_telescope (f : Times L → ℝ) :
    (∑ j : Fin L,(f j.succ-f j.castSucc))=f (Fin.last L)-f 0 := by
  rw [sum_sub_distrib]
  have he := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  linarith only [he]

noncomputable def normal (c s : ℝ) (x : History L) (i : Times L) :=
  s*x (i,false)-c*x (i,true)

noncomputable def walk (c s : ℝ) (x : History L) (t i : Times L) :=
  |x (min t i,true)|-|normal c s x (max t i)|

noncomputable def jump (x : History L) (i : Fin L) :=
  (x (i.castSucc,false)-x (i.succ,false))^2+(x (i.castSucc,true)-x (i.succ,true))^2

theorem signed_square (x y : ℝ) : (|x|-|y|)^2 ≤ (x-y)^2 := by
  rw [←sq_abs,←sq_abs (x-y)]
  exact pow_le_pow_left₀ (abs_nonneg _) (abs_abs_sub_abs_le _ _) 2

theorem normal_jump (h : c^2+s^2=1) (x : History L) (j : Fin L) :
    (normal c s x j.castSucc-normal c s x j.succ)^2≤jump x j := by
  dsimp [normal,jump]
  have e := sq_nonneg
    (c*(x (j.castSucc,false)-x (j.succ,false))+s*(x (j.castSucc,true)-x (j.succ,true)))
  linarith only [e,congrArg (fun z => z*((x (j.castSucc,false)-x (j.succ,false))^2+
      (x (j.castSucc,true)-x (j.succ,true))^2)) h]

theorem walk_jump (h : c^2+s^2=1) (x : History L) (t : Times L) (j : Fin L) :
    (walk c s x t j.succ-walk c s x t j.castSucc)^2≤jump x j := by
  by_cases h1 : t≤j.castSucc
  · have h2 : t≤j.succ := h1.trans (show j.val≤j.val+1 from Nat.le_succ _)
    rw [walk,walk,min_eq_left h1,min_eq_left h2,max_eq_right h1,max_eq_right h2,
      sub_sub_sub_cancel_left]
    exact (signed_square _ _).trans (normal_jump h x j)
  have h2 : j.succ≤t := Nat.lt_of_not_ge (show ¬ t.val≤j.val from h1)
  have h3 := le_of_not_ge h1
  rw [walk,walk,min_eq_right h2,min_eq_right h3,max_eq_left h2,max_eq_left h3,
    sub_sub_sub_cancel_right]
  refine (signed_square _ _).trans ?_
  unfold jump
  linarith only [sq_nonneg (x (j.castSucc,false)-x (j.succ,false))]

theorem walk_total (c s : ℝ) (x : History L) (t : Times L) :
    |x (0,true)|+|normal c s x (Fin.last L)|+
        ∑ j : Fin L,(walk c s x t j.succ-walk c s x t j.castSucc)=
      |x (t,true)|+|normal c s x t| := by
  have hl : 0≤t := Nat.zero_le t.val
  have hu : t≤Fin.last L := Nat.le_of_lt_succ t.isLt
  rw [chain_telescope,walk,walk,min_eq_left hu,max_eq_right hu,min_eq_right hl,max_eq_left hl]
  ring

#print axioms chain_telescope
#print axioms signed_square
#print axioms normal_jump
#print axioms walk_jump
#print axioms walk_total
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {c s : ℝ}

noncomputable def raw (L : ℕ) : Kind L → ℝ
  | .inl _ => 1
  | .inr _ => √2

noncomputable def scale (L : ℕ) := 2+√2*(L:ℝ)
noncomputable def simple (L : ℕ) (i : Kind L) := raw L i/scale L

theorem scale_pos (L : ℕ) : 0<scale L := by unfold scale;positivity
theorem raw_pos (L : ℕ) (i : Kind L) : 0<raw L i := by cases i <;> simp [raw]

theorem raw_sum (L : ℕ) : (∑ i,raw L i)=scale L := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp [raw,scale]
  ring

theorem simple_prices (L : ℕ) : Prices (simple L) := by
  refine ⟨fun i => (div_pos (raw_pos L i) (scale_pos L)).le,?_⟩
  simp only [simple,←sum_div,raw_sum,div_self (scale_pos L).ne']

noncomputable def pay (c s : ℝ) (x : History L) : Kind L → ℝ
  | .inl false => x (0,true)^2
  | .inl true => normal c s x (Fin.last L)^2
  | .inr j => √2/2*jump x j

noncomputable def weight (c s : ℝ) (x : History L) (t : Times L) : Kind L → ℝ
  | .inl false => |x (0,true)|
  | .inl true => |normal c s x (Fin.last L)|
  | .inr j => walk c s x t j.succ-walk c s x t j.castSucc

theorem pay_pos (c s : ℝ) (x : History L) (i : Kind L) : 0≤pay c s x i := by
  rcases i with (_|_)|j <;> simp only [pay,jump] <;> positivity

theorem weight_bd (h : c^2+s^2=1) (x : History L) (t : Times L) (i : Kind L) :
    weight c s x t i^2 ≤ raw L i * pay c s x i := by
  rcases i with (_|_)|j
  · simp [weight,pay,raw]
  · simp [weight,pay,raw]
  simp only [weight,pay,raw]
  refine (walk_jump h x t j).trans_eq ?_
  rw [←mul_assoc,←mul_div_assoc,←sq,sq_sqrt (by norm_num)]
  ring

theorem weight_sum (c s : ℝ) (x : History L) (t : Times L) :
    (∑ i,weight c s x t i)=|x (t,true)|+|normal c s x t| := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,add_comm (weight c s x t (.inl true))]
  exact walk_total c s x t

theorem pay_sum (c s : ℝ) (x : History L) :
    (∑ i,pay c s x i)=scale L*clock c s (simple L) x := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool,clock,mul_add,mul_add,mul_sum]
  have hs := scale_pos L
  congr 1
  · simp only [pay,normal,simple,raw]
    field_simp
    ring
  apply sum_congr rfl
  intro j _
  simp only [pay,edgePrice,simple,raw,jump]
  field_simp
  ring

#print axioms scale_pos
#print axioms raw_pos
#print axioms raw_sum
#print axioms simple_prices
#print axioms pay_pos
#print axioms weight_bd
#print axioms weight_sum
#print axioms pay_sum
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s : ℝ}

theorem pair_radius (hc : 0≤c) (hs : c^2+s^2=1) (a b : ℝ) :
    s^2*(a^2+b^2)≤(|b|+|s*a-c*b|)^2 := by
  have hu : c≤1 := by nlinarith [sq_nonneg s]
  have he : c*b*(s*a-c*b)≤|b| * |s*a-c*b| := by
    rw [←abs_mul,mul_assoc]
    exact (le_abs_self _).trans (by
      rw [abs_mul c,abs_of_nonneg hc]
      exact mul_le_of_le_one_left (abs_nonneg _) hu)
  linarith only [he,sq_abs b,sq_abs (s*a-c*b),congrArg (fun z => z*b^2) hs]

theorem time_lower (hc : 0≤c) (hs : c^2+s^2=1) (x : History L) (t : Times L) :
    s^2*(x (t,false)^2+x (t,true)^2)≤scale L^2*clock c s (simple L) x := by
  have he := sum_sq_le_sum_mul_sum_of_sq_le_mul (r:=weight c s x t)
    (f:=raw L) (g:=pay c s x) univ (fun i _ => (raw_pos L i).le)
    (fun i _ => pay_pos c s x i) (fun i _ => weight_bd hs x t i)
  rw [raw_sum,pay_sum,weight_sum,←mul_assoc,←sq] at he
  exact (pair_radius hc hs _ _).trans he

noncomputable def easy (L : ℕ) (s : ℝ) := s^2/(((L:ℝ)+1)*scale L^2)

theorem simple_floor (L : ℕ) (hc : 0≤c) (hs : c^2+s^2=1) :
    Floor c s (simple L) (easy L s) := by
  intro x
  have he := sum_le_sum (s:=univ) fun t _ => time_lower hc hs x t
  rw [←mul_sum,←history_norm,sum_const,card_univ,nsmul_eq_mul] at he
  simp only [Times,Fintype.card_fin,Nat.cast_add,Nat.cast_one] at he
  have hz := scale_pos L
  rw [easy,div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith only [he]

theorem small_angles (L : ℕ) {δ : ℝ} (hp : 0<δ) (hb : δ≤π/2) :
    gain L*(sin δ/δ)^2*baseline L δ ≤ easy L (sin δ) := by
  have hv := UniformAngle.standard L hp hb
  have hs : 0<sin (δ/(2*((L:ℝ)+1))) :=
    sin_pos_of_pos_of_lt_pi hv.pos (by linarith [hv.max_step,pi_pos])
  have he := pow_le_pow_left₀ hs.le (sin_lt hv.pos).le 2
  have hz : scale L=√2*((L:ℝ)+√2) := by
    rw [scale,mul_add,←sq,sq_sqrt (by norm_num)];ring
  rw [hv.base,half_angle,easy,hz,mul_pow,sq_sqrt (by norm_num),gain]
  calc
    _ ≤ ((L:ℝ)+1)*((L:ℝ)+2)/((L:ℝ)+√2)^2*(sin δ/δ)^2*
        (2*(δ/(2*((L:ℝ)+1)))^2/((L:ℝ)+2)) := by
          have : 0<sin δ := angle_sin hp hb
          gcongr
    _ = _ := by field_simp

#print axioms pair_radius
#print axioms time_lower
#print axioms simple_floor
#print axioms small_angles
end ClockPrices

namespace ClockPrices
open Finset

open Real Filter Topology
variable {L : ℕ}

def RatioCap (L : ℕ) (b : ℝ) :=
   ∀ δ : ℝ,0<δ → δ≤π/2 → ∀ (v : Kind L → ℝ) r, Prices v →
    Floor (cos δ) (sin δ) v r → r≤b*baseline L δ

theorem optimal_coefficient (L : ℕ) : IsLeast {b : ℝ | RatioCap L b} (gain L) := by
  constructor
  · exact fun _ hp hb _ _ hv hr => price_comparison hp hb hv hr
  intro b h
  have ht : Tendsto (fun t : ℝ => gain L*(sin t/t)^2) (𝓝[>] 0) (𝓝 (gain L)) := by
    simpa only [one_pow,mul_one] using
      ((tendsto_sin_div_nhdsNE_zero.mono_left (nhdsGT_le_nhdsNE (0:ℝ))).pow 2).const_mul (gain L)
  apply le_of_tendsto_of_tendsto ht (tendsto_const_nhds (x:=b))
  have hu : ∀ᶠ t : ℝ in 𝓝[>] 0,t<π/2 :=
    (eventually_lt_nhds pi_div_two_pos).filter_mono nhdsWithin_le_nhds
  have hl : ∀ᶠ t : ℝ in 𝓝[>] 0,0<t := eventually_mem_nhdsWithin
  filter_upwards [hl,hu] with δ hp hb
  have hs := h δ hp hb.le (simple L) _ (simple_prices L)
    (simple_floor L (angle_cos hp hb.le) (by rw [add_comm,sin_sq_add_cos_sq]))
  exact le_of_mul_le_mul_right ((small_angles L hp hb.le).trans hs) (baseline_pos L hp hb.le)

theorem sharp_ratio :
    IsLeast {b : ℝ | ∀ L : ℕ, 1≤L → RatioCap L b} (18-12*√2) := by
  constructor
  · exact fun _ _ _ hp hb _ _ hv hr => ratio_bound hp hb hv hr
  intro b h
  have hg : gain 1=18-12*√2 := by
    have e := gain_formula 1
    rw [gain,div_eq_iff (by positivity : ((1:ℕ)+√(2:ℝ))^2≠0)]
    norm_num at e ⊢
    linarith only [e]
  exact hg ▸ (optimal_coefficient 1).2 (h 1 le_rfl)

#print axioms optimal_coefficient
#print axioms sharp_ratio
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x y : ι → ℝ} {w v : β → ℝ} {r d : ℝ}

noncomputable def loss (p : ι → β) (C : Matrix ι ι ℝ) (w : β → ℝ) (r : ℝ) (x : ι → ℝ) :=
  bill p x w-r*qform C x

theorem kernel_shift {M : Matrix ι ι ℝ} (hm : M.PosSemidef)
    (h : x ⬝ᵥ M *ᵥ x=0) (y : ι → ℝ) (a : ℝ) :
    (y-a • x) ⬝ᵥ M *ᵥ (y-a • x)=y ⬝ᵥ M *ᵥ y := by
  have hx : M *ᵥ x=0 := hm.dotProduct_mulVec_zero_iff.mp (by rw [star_trivial];exact h)
  have ht := (isHermitian_iff_isSymm.mp hm.isHermitian)
  rw [mulVec_sub,mulVec_smul,hx,smul_zero,sub_zero,sub_dotProduct,smul_dotProduct,
    symmetric_value ht x y,hx,dotProduct_zero,smul_zero,sub_zero]

theorem zero_shift (hc : Good p C) (h : Secures p C w r) (he : r*qform C x=bill p x w)
    (y : ι → ℝ) (a : ℝ) : loss p C w r (y-a • x)=loss p C w r y := by
  classical
  have hm := secure_psd hc.tr h
  have h0 : x ⬝ᵥ margin p C w r *ᵥ x=0 := by rw [margin_form,he,sub_self]
  have hs := kernel_shift hm h0 y a
  rwa [margin_form,margin_form] at hs

theorem test_shift (hc : Good p C) (h : Secures p C w r) (hr : 0≤r)
    (he : r*qform C x=bill p x w) (hy : ∀ b,cost p y b=1)
    (hw : Prices w) (a : ℝ) (hd : ∀ b,cost p (y-a • x) b ≤ d) :
    1-d ≤ r*qform C y := by
  have hs := zero_shift hc h he y a
  have h1 : bill p y w=1 := by simp only [bill,hy,mul_one,hw.total]
  have h2 : bill p (y-a • x) w≤d := by
    calc
      _ ≤ ∑ b,w b*d := sum_le_sum fun b _ => mul_le_mul_of_nonneg_left (hd b) (hw.nn b)
      _ = d := by rw [←sum_mul,hw.total,one_mul]
  unfold loss at hs
  linarith only [hs,h1,h2,mul_nonneg hr (hc.quad (y-a • x))]

theorem compare_shift (hc : Good p C) (h : Secures p C w r) (hr : 0≤r)
    (he : r*qform C x=bill p x w) (hy : ∀ b,cost p y b=1)
    (hw : Prices w) (a : ℝ) (hd : ∀ b,cost p (y-a • x) b ≤ d)
    {R : ℝ} (hp : 0≤R) (hv : Prices v) (hR : Secures p C v R) : (1-d)*R≤r := by
  have ht := hR y
  simp only [bill,hy,mul_one,hv.total] at ht
  linarith only [mul_le_mul_of_nonneg_right (test_shift hc h hr he hy hw a hd) hp,
    mul_le_mul_of_nonneg_left ht hr]

#print axioms kernel_shift
#print axioms zero_shift
#print axioms test_shift
#print axioms compare_shift
end ClockPrices

namespace ClockPrices
open Finset

open Matrix
variable {ι β : Type} [Fintype ι] [Fintype β] [DecidableEq β]
    {p : ι → β} {C : Matrix ι ι ℝ} {x y : ι → ℝ} {w v : β → ℝ} {r d : ℝ}
variable {B m : ℝ}

omit [Fintype β] in
theorem normalized_cost (h : ∀ b, 0<length p x b) (b : β) :
    cost p (normalize p x) b=1 := by
  have hh : 0≤cost p x b := sum_nonneg fun _ _ => sq_nonneg _
  have he : length p x b^2=cost p x b := Real.sq_sqrt hh
  have hc (i : ι) (hi : i∈cell p b) :
      normalize p x i^2=x i^2/length p x b^2 := by rw [normalize,in_cell.mp hi,div_pow]
  rw [cost,sum_congr rfl hc,←sum_div]
  change cost p x b/length p x b^2=1
  rw [←he,div_self (pow_ne_zero _ (h b).ne')]

omit [Fintype β] in
theorem shifted_cost (h : ∀ b,0<length p x b) (a : ℝ) (b : β) :
    cost p (normalize p x-a • x) b=(1-a*length p x b)^2 := by
  have he (i : ι) (hi : i∈cell p b) :
      ((normalize p x-a • x) i)^2=(1-a*length p x b)^2*normalize p x i^2 := by
    rw [Pi.sub_apply,Pi.smul_apply,smul_eq_mul,normalize,in_cell.mp hi]
    have := h b
    field_simp
  rw [cost,sum_congr rfl he,←mul_sum]
  change (1-a*length p x b)^2*cost p (normalize p x) b=_
  rw [normalized_cost h,mul_one]

theorem squared_interval {z : ℝ} (hm : 0<m) (hB : 0<B) (hl : m*B≤z) (hu : z≤B) :
    (1-2/((1+m)*B)*z)^2 ≤ ((1-m)/(1+m))^2 := by
  field_simp
  linarith only [mul_nonneg (sub_nonneg.mpr hl) (sub_nonneg.mpr hu)]

theorem norm_test (hc : Good p C) (h : Secures p C w r) (hr : 0≤r)
    (he : r*qform C x=bill p x w) (hw : Prices w) (hm : 0<m) (hB : 0<B)
    (hb : ∀ b,(m*B)^2≤cost p x b ∧ cost p x b≤B^2)
    {R : ℝ} (hp : 0≤R) (hv : Prices v) (hR : Secures p C v R) :
    (1-((1-m)/(1+m))^2)*R≤r := by
  have hh (b : β) : length p x b^2=cost p x b :=
    Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _)
  have hl (b : β) : m*B≤length p x b :=
    le_of_sq_le_sq ((hb b).1.trans_eq (hh b).symm) (Real.sqrt_nonneg _)
  have hu (b : β) : length p x b≤B := le_of_sq_le_sq ((hh b).trans_le (hb b).2) hB.le
  have hz (b : β) : 0<length p x b := (mul_pos hm hB).trans_le (hl _)
  refine compare_shift hc h hr he (normalized_cost hz) hw (2/((1+m)*B)) ?_ hp hv hR
  intro b
  rw [shifted_cost hz]
  exact squared_interval hm hB (hl b) (hu b)

#print axioms normalized_cost
#print axioms shifted_cost
#print axioms squared_interval
#print axioms norm_test
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {L : ℕ} {c s r R B m : ℝ} {x : History L} {w v : Kind L → ℝ}

noncomputable def lineCost (c s : ℝ) (x : History L) : Kind L → ℝ
  | .inl false => x (0,true)^2
  | .inl true => normal c s x (Fin.last L)^2
  | .inr j => jump x j/2

theorem line_sum (c s : ℝ) (x : History L) (w : Kind L → ℝ) :
    clock c s w x=∑ b,w b*lineCost c s x b := by
  rw [Fintype.sum_sum_type,Fintype.sum_bool]
  simp only [lineCost,clock,normal,edgePrice,jump]
  congr 1
  · ring
  exact sum_congr rfl fun _ _ => by ring

theorem forward_cost (c s : ℝ) (x : History L) (b : Kind L) :
    cost label (forward c s x) b=lineCost c s x b := by
  have he := price_clock c s (fun i => if b=i then (1:ℝ) else 0) x
  rw [line_sum] at he
  simpa [bill,ite_mul] using he

theorem secured_clock (c : ℝ) (hs : 0<s) :
    Floor c s w r ↔ Secures label (gram (rebuild L c s)) w r := by
  rw [floor_iff,residual_iff _ _ _ (write_after_read c hs) (read_after_write c hs)]

theorem clock_norm_test (hc : 0≤c) (hs : 0<s) (hw : Prices w) (hf : Floor c s w r)
    (hr : 0≤r) (hx : r*(x ⬝ᵥ x)=clock c s w x)
    (hm : 0<m) (hB : 0<B)
    (hb : ∀ b,(m*B)^2≤lineCost c s x b ∧ lineCost c s x b≤B^2)
    (hp : 0≤R) (hv : Prices v) (hR : Floor c s v R) :
    (1-((1-m)/(1+m))^2)*R≤r := by
  apply norm_test (x:=forward c s x) (clock_good L hc hs) ((secured_clock c hs).mp hf)
    hr _ hw hm hB _ hp hv ((secured_clock c hs).mp hR)
  · rw [gram_value,write_after_read _ hs,price_clock]
    exact hx
  intro b
  rw [forward_cost]
  exact hb b

#print axioms line_sum
#print axioms forward_cost
#print axioms secured_clock
#print axioms clock_norm_test
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {L : ℕ} {r u : ℝ}

theorem scalar_at {v a b : Times L → ℝ} (hv : ∀ i,0<v i)
    (he : ∀ i,a i+b i=(2-r)*v i)
    (ha : ∀ j : Fin L,a j.succ=v j.castSucc) (hb : ∀ j : Fin L,b j.castSucc=v j.succ) :
    r*(∑ i,v i^2)=strain v+(1-a 0/v 0)*v 0^2+
      (1-b (Fin.last L)/v (Fin.last L))*v (Fin.last L)^2 := by
  let f := fun i => (1-a i/v i)*v i^2
  let g := fun i => (1-b i/v i)*v i^2
  have e (i : Times L) : r*v i^2=f i+g i := by
    have h := hv i
    dsimp [f,g]
    field_simp
    linarith only [he i,congrArg (fun z => z*v i) (he i)]
  have h (j : Fin L) : g j.castSucc+f j.succ=(v j.castSucc-v j.succ)^2 := by
    dsimp [f,g]
    rw [ha,hb]
    have hp := hv j.succ
    have hq := hv j.castSucc
    field_simp
    ring
  rw [mul_sum]
  simp only [e]
  rw [add_ends]
  simp only [h,strain,f,g]
  ring

noncomputable def curve (L : ℕ) (f : ℝ → ℝ) (u : ℝ) (i : Times L) := f (bearing u u i)
noncomputable def sweep (L : ℕ) (u : ℝ) := 2*((L:ℝ)+1)*u

theorem curve_at {f : ℝ → ℝ}
    (he : ∀ t,f (t-2*u)+f (t+2*u)=2*cos (2*u)*f t)
    (hf : ∀ i : Times L,0<f (bearing u u i)) :
    2*(1-cos (2*u))*(∑ i,curve L f u i^2) =
      strain (curve L f u)+(1-f (-u)/f u)*f u^2+
       (1-f (sweep L u+u)/f (sweep L u-u))*f (sweep L u-u)^2 := by
  have ee (i : Times L) :
      f (bearing u u i-2*u)+f (bearing u u i+2*u)=
        (2-2*(1-cos (2*u)))*f (bearing u u i) := by rw [he];ring
  have em (j : Fin L) : f (bearing u u j.succ-2*u)=f (bearing u u j.castSucc) := by
    rw [bearing_step,add_sub_cancel_right]
  have ep (j : Fin L) : f (bearing u u j.castSucc+2*u)=f (bearing u u j.succ) := by
    rw [bearing_step]
  have h := scalar_at (v:=curve L f u) (a:=fun i => f (bearing u u i-2*u))
    (b:=fun i => f (bearing u u i+2*u)) (r:=2*(1-cos (2*u))) hf ee em ep
  simpa only [curve,bearing_start,bearing_end,show u-2*u= -u by ring,
    show u+2*(L:ℝ)*u=sweep L u-u by unfold sweep;ring,show sweep L u-u+2*u=sweep L u+u by ring] using h

theorem curve_under {f : ℝ → ℝ}
    (he : ∀ t,f (t-2*u)+f (t+2*u)=2*cos (2*u)*f t)
    (hf : ∀ i : Times L,0<f (bearing u u i)) (x : Times L → ℝ) :
    2*(1-cos (2*u))*(∑ i,x i^2) ≤ strain x+(1-f (-u)/f u)*x 0^2+
        (1-f (sweep L u+u)/f (sweep L u-u))*x (Fin.last L)^2 := by
  simpa only [show u-2*u= -u by ring,show u+2*(L:ℝ)*u=sweep L u-u by unfold sweep;ring,
    show sweep L u-u+2*u=sweep L u+u by ring] using arc_chain he hf x

#print axioms scalar_at
#print axioms curve_at
#print axioms curve_under
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {L : ℕ} {c s r R B m : ℝ} {x : History L} {w v : Kind L → ℝ}

theorem boundary_young (hc : 0≤c) (hs : 0<s) {a b : ℝ} (ha : 0<a) (hb : 0<b) (y z : ℝ) :
    (1-(a-√2*s*(s*a-c*b))/a)*y^2+(1-(b+√2*c*(s*a-c*b))/b)*z^2 ≤
      √2*(s*y-c*z)^2 := by
  field_simp
  linarith only [mul_nonneg (mul_nonneg (show 0≤√(2:ℝ) by positivity)
    (mul_nonneg hc hs.le)) (sq_nonneg (b*y-a*z))]

theorem boundary_value (c s : ℝ) {a b : ℝ} (ha : 0<a) (hb : 0<b) :
    (1-(a-√2*s*(s*a-c*b))/a)*a^2+(1-(b+√2*c*(s*a-c*b))/b)*b^2 =
      √2*(s*a-c*b)^2 := by
  field_simp
  ring

noncomputable def waveValue (L : ℕ) (u : ℝ) := (1-cos (2*u))/((L:ℝ)+√2)

theorem wave_pos {u : ℝ} (hp : 0<u) (hu : u≤π/4) (L : ℕ) : 0<waveValue L u := by
  have hs := sin_pos_of_pos_of_lt_pi hp (by linarith [pi_pos])
  rw [waveValue,half_angle]
  positivity

theorem simple_scale (L : ℕ) : scale L=√2*((L:ℝ)+√2) := by
  rw [scale,mul_add,←sq,sq_sqrt (by norm_num)];ring

theorem simple_bill (x : History L) (c s : ℝ) :
    (2*((L:ℝ)+√2))*clock c s (simple L) x=
      strain (fun i => x (i,false))+strain (fun i => x (i,true))+
      √2*x (0,true)^2+√2*(s*x (Fin.last L,false)-c*x (Fin.last L,true))^2 := by
  have h : 2*((L:ℝ)+√2)=√2*scale L := by
    rw [simple_scale,←mul_assoc,←sq,sq_sqrt (by norm_num)]
  rw [h,mul_assoc,←pay_sum,Fintype.sum_sum_type,Fintype.sum_bool,mul_add,mul_sum]
  have he (j : Fin L) : √2*pay c s x (.inr j)=jump x j := by
    rw [pay,←mul_assoc,←mul_div_assoc,←sq,sq_sqrt (by norm_num)]
    ring
  simp only [he]
  simp only [pay,normal,jump,sum_add_distrib,strain]
  ring

#print axioms boundary_young
#print axioms boundary_value
#print axioms wave_pos
#print axioms simple_scale
#print axioms simple_bill
end ClockPrices

namespace ClockPrices
open Finset

open Matrix Real
variable {L : ℕ} {c s u : ℝ} {f g : ℝ → ℝ}

structure Mode (L : ℕ) (c s u : ℝ) (f g : ℝ → ℝ) : Prop where
  cos : 0≤c
  sine : 0<s
  left : ∀ i : Times L,0<f (bearing u u i)
  right : ∀ i : Times L,0<g (bearing u u i)
  cf : ∀ t,f (t-2*u)+f (t+2*u)=2*Real.cos (2*u)*f t
  cg : ∀ t,g (t-2*u)+g (t+2*u)=2*Real.cos (2*u)*g t
  af : f (-u)=f u
  ag : g (-u)=(1-√2)*g u
  bf : f (sweep L u+u)=f (sweep L u-u)-√2*s*(s*f (sweep L u-u)-c*g (sweep L u-u))
  bg : g (sweep L u+u)=g (sweep L u-u)+√2*c*(s*f (sweep L u-u)-c*g (sweep L u-u))

theorem curve_end (L : ℕ) (u : ℝ) :
    bearing u u (Fin.last L)=sweep L u-u := by
  rw [bearing_end,sweep]
  ring

theorem Mode.initial (h : Mode L c s u f g) :
    (1-f (-u)/f u)=0 ∧ 1-g (-u)/g u=√2 := by
  have ha := h.left 0
  have hb := h.right 0
  rw [bearing_start] at ha hb
  rw [h.af,h.ag,div_self ha.ne',mul_div_cancel_right₀ _ hb.ne']
  constructor <;> ring

theorem Mode.final (h : Mode L c s u f g) :
    0<f (sweep L u-u) ∧ 0<g (sweep L u-u) := by
  rw [←curve_end]
  exact ⟨h.left _,h.right _⟩

theorem Mode.lower (h : Mode L c s u f g) :
    Floor c s (simple L) (waveValue L u) := by
  intro x
  have h1 := curve_under h.cf h.left (fun i => x (i,false))
  have h2 := curve_under h.cg h.right (fun i => x (i,true))
  rw [h.initial.1,h.bf] at h1
  rw [h.initial.2,h.bg] at h2
  have h3 := boundary_young h.cos h.sine h.final.1 h.final.2
    (x (Fin.last L,false)) (x (Fin.last L,true))
  apply le_of_mul_le_mul_left _ (show 0<2*((L:ℝ)+√2) by positivity)
  rw [simple_bill,←mul_assoc,waveValue,mul_assoc 2,mul_div_cancel₀ _ (by positivity),
    history_norm,sum_add_distrib]
  linarith only [h1,h2,h3]

noncomputable def modePath (L : ℕ) (u : ℝ) (f g : ℝ → ℝ) :=
    combine (curve L f u) (curve L g u)

theorem Mode.equality (h : Mode L c s u f g) :
    let x := modePath L u f g
    waveValue L u*(x ⬝ᵥ x)=clock c s (simple L) x := by
  have h1 := curve_at h.cf h.left
  have h2 := curve_at h.cg h.right
  rw [h.initial.1,h.bf] at h1
  rw [h.initial.2,h.bg] at h2
  have h3 := boundary_value c s h.final.1 h.final.2
  dsimp only
  apply mul_left_cancel₀ (show 2*((L:ℝ)+√2)≠0 by positivity)
  rw [simple_bill,←mul_assoc,waveValue,mul_assoc 2,mul_div_cancel₀ _ (by positivity),
    history_norm,sum_add_distrib]
  simp only [modePath,combine,curve,bearing_start,curve_end]
  simp only [strain,curve] at h1 h2 ⊢
  linarith only [h1,h2,h3]

#print axioms curve_end
#print axioms Mode.initial
#print axioms Mode.final
#print axioms Mode.lower
#print axioms Mode.equality
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s u k A : ℝ}

structure Phase (L : ℕ) (c s u k A : ℝ) : Prop where
  hc : 0≤c
  hs : 0<s
  unit : c^2+s^2=1
  pos : 0<u
  top : sweep L u≤π/2
  slope : k*cos u=(√2-1)*sin u
  factor : A*sin (sweep L u)=s
  endAngle : c=cos (sweep L u)-k*sin (sweep L u)

theorem Phase.uniform (h : Phase L c s u k A) : UniformAngle L (sweep L u) u :=
  ⟨h.pos,h.top,rfl⟩

theorem Phase.full (h : Phase L c s u k A) : 0<sweep L u := by
  unfold sweep
  have := h.pos
  positivity

theorem Phase.wave_sin (h : Phase L c s u k A) : 0<sin (sweep L u) :=
  angle_sin h.full h.top

theorem Phase.base_cos (h : Phase L c s u k A) : 0<cos u := by
  have e := h.uniform.cosine 0
  rwa [bearing_start] at e

theorem Phase.base_sin (h : Phase L c s u k A) : 0<sin u := by
  have e := h.uniform.sine 0
  rwa [bearing_start] at e

theorem Phase.k_pos (h : Phase L c s u k A) : 0<k :=
  pos_of_mul_pos_left (h.slope.trans_gt (mul_pos (by linarith [root_gt]) h.base_sin)) h.base_cos.le

theorem Phase.A_pos (h : Phase L c s u k A) : 0<A :=
  pos_of_mul_pos_left (h.factor.trans_gt h.hs) h.wave_sin.le

theorem phase_exists (L : ℕ) (hc : 0≤c) (hs : 0<s) (he : c^2+s^2=1) :
    ∃ u k A,Phase L c s u k A := by
  let t := (π/2)/(2*((L:ℝ)+1))
  have ht := UniformAngle.standard L pi_div_two_pos le_rfl
  let f := fun x => (cos (sweep L x)-c)*cos x-(√2-1)*sin x*sin (sweep L x)
  have h0 : 0<f 0 := by
    simp [f,sweep]
    nlinarith [sq_pos_of_pos hs]
  have hd : sweep L t=π/2 := ht.total.symm
  have hf : f t≤0 := by
    have hu : 0<cos t := cos_pos_of_mem_Ioo
      ⟨by dsimp [t];linarith [ht.pos,pi_pos],by dsimp [t];linarith [ht.max_step,pi_pos]⟩
    have hv : 0<sin t := sin_pos_of_pos_of_lt_pi ht.pos (by linarith [ht.max_step,pi_pos])
    dsimp only [f]
    rw [hd,cos_pi_div_two,sin_pi_div_two]
    linarith only [mul_nonneg hc hu.le,mul_pos (show 0<√(2:ℝ)-1 by linarith [root_gt]) hv]
  have hb : Continuous f := by unfold f sweep;fun_prop
  obtain ⟨x,⟨hx,hx'⟩,hz⟩ := intermediate_value_Icc' (show 0≤t from ht.pos.le)
    hb.continuousOn (show (0:ℝ) ∈ Set.Icc (f t) (f 0) from ⟨hf,h0.le⟩)
  have hp : 0<x := hx.lt_of_ne (by rintro rfl;linarith)
  have ht' : sweep L x≤π/2 := (mul_le_mul_of_nonneg_left hx' (by positivity :
    0≤2*((L:ℝ)+1))).trans_eq hd
  have hu : 0<cos x := cos_pos_of_mem_Ioo ⟨by linarith [pi_pos],by
    have hr : t≤π/4 := ht.max_step
    linarith [pi_pos]⟩
  have hv := angle_sin (show 0<sweep L x by unfold sweep;positivity) ht'
  refine ⟨x,(√2-1)*sin x/cos x,s/sin (sweep L x),hc,hs,he,hp,ht',
    div_mul_cancel₀ _ hu.ne',div_mul_cancel₀ _ hv.ne',?_⟩
  dsimp only [f] at hz
  field_simp
  linarith only [hz]

#print axioms Phase.uniform
#print axioms Phase.full
#print axioms Phase.wave_sin
#print axioms Phase.base_cos
#print axioms Phase.base_sin
#print axioms Phase.k_pos
#print axioms Phase.A_pos
#print axioms phase_exists
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s u k A : ℝ}

noncomputable def componentA (A t : ℝ) := A*cos t
noncomputable def componentB (k t : ℝ) := sin t+k*cos t

theorem Phase.reflectA (h : Phase L c s u k A) (t : ℝ) :
    componentA A (sweep L u-t) = c*componentA A t+s*componentB k t := by
  unfold componentA componentB
  rw [cos_sub,h.endAngle,←h.factor]
  ring

theorem Phase.reflectB (h : Phase L c s u k A) (t : ℝ) :
    componentB k (sweep L u-t) = s*componentA A t-c*componentB k t := by
  have ha := h.reflectA (sweep L u-t)
  rw [sub_sub_cancel,h.reflectA] at ha
  apply mul_left_cancel₀ h.hs.ne'
  linarith only [ha,congrArg (fun z => z*componentA A t) h.unit]

theorem Phase.tail (h : Phase L c s u k A) :
    s*componentA A (sweep L u-u)-c*componentB k (sweep L u-u)=componentB k u := by
  rw [←h.reflectB,sub_sub_cancel]

theorem Phase.y0 (h : Phase L c s u k A) : componentB k u=√2*sin u := by
  rw [componentB,h.slope];ring

theorem Phase.y_prev (h : Phase L c s u k A) :
    componentB k (-u)=(1-√2)*componentB k u := by
  rw [h.y0,componentB,sin_neg,cos_neg,h.slope]
  linear_combination sin u*sq_sqrt (by norm_num : 0≤(2:ℝ))

theorem Phase.mode (h : Phase L c s u k A) :
    Mode L c s u (componentA A) (componentB k) := by
  have ha : componentA A (-u)=componentA A u := by rw [componentA,cos_neg];rfl
  refine ⟨h.hc,h.hs,fun i => mul_pos h.A_pos (h.uniform.cosine i),
    fun i => add_pos (h.uniform.sine i) (mul_pos h.k_pos (h.uniform.cosine i)),
    ?_,?_,ha,h.y_prev,?_,?_⟩
  · intro t
    simp only [componentA,cos_add,cos_sub]
    ring
  · intro t
    simp only [componentB,cos_add,cos_sub,sin_add,sin_sub]
    ring
  · rw [h.tail,←sub_neg_eq_add,h.reflectA,ha,h.y_prev,h.reflectA]
    ring
  rw [h.tail,←sub_neg_eq_add,h.reflectB,ha,h.y_prev,h.reflectB]
  ring

#print axioms Phase.reflectA
#print axioms Phase.reflectB
#print axioms Phase.tail
#print axioms Phase.y0
#print axioms Phase.y_prev
#print axioms Phase.mode
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s u k A : ℝ}

theorem Phase.amplitude (h : Phase L c s u k A) :
    (A^2-1+k^2)*sin (sweep L u)=2*k*cos (sweep L u) := by
  apply mul_right_cancel₀ h.wave_sin.ne'
  have he := h.unit
  rw [h.endAngle,←h.factor] at he
  linarith only [he,sin_sq_add_cos_sq (sweep L u)]

noncomputable def shape (k A t : ℝ) := (A*sin t)^2+(cos t-k*sin t)^2

theorem Phase.formula (h : Phase L c s u k A) (t : ℝ) :
    (1-shape k A t)*sin (sweep L u)= 2*k*(sin t*sin (sweep L u-t)) := by
  rw [shape,sin_sub]
  linear_combination -sin t^2*h.amplitude -
    sin (sweep L u)*sin_sq_add_cos_sq t

theorem product_half {β t : ℝ} (hp : 0<β) (ht : β≤π/2) (hl : 0≤t) (hu : t≤β) :
    0≤2*(sin t*sin (β-t)) ∧ 2*(sin t*sin (β-t))≤sin β := by
  have ha := angle_sin hp ht
  have hb := angle_cos hp ht
  have h1 := sin_nonneg_of_nonneg_of_le_pi hl (by linarith [pi_pos])
  have h2 := sin_nonneg_of_nonneg_of_le_pi (sub_nonneg.mpr hu) (by linarith [pi_pos])
  constructor
  · positivity
  have hc : 1≤sin β+cos β := by nlinarith [sin_sq_add_cos_sq β,mul_nonneg ha.le hb]
  have hd := cos_sub t (β-t)
  have he : cos β=cos t*cos (β-t)-sin t*sin (β-t) := by
    rw [←cos_add,add_sub_cancel]
  linarith only [hc,hd,he,cos_le_one (t-(β-t))]

theorem Phase.shape_range (h : Phase L c s u k A) {t : ℝ} (hl : 0≤t) (hu : t≤sweep L u) :
    1-k≤shape k A t ∧ shape k A t≤1 := by
  obtain ⟨ha,hb⟩ := product_half h.full h.top hl hu
  have hf := h.formula t
  constructor
  · apply le_of_mul_le_mul_right _ h.wave_sin
    linarith only [hf,mul_le_mul_of_nonneg_left hb h.k_pos.le]
  apply le_of_mul_le_mul_right _ h.wave_sin
  linarith only [hf,mul_nonneg h.k_pos.le ha]

theorem Phase.slope_max (h : Phase L c s u k A) (hL : 2≤L) : k≤0.112 := by
  have hl : 2≤(L:ℝ) := by exact_mod_cast hL
  have ht : 2*u≤π/6 := by
    have he := h.top
    unfold sweep at he
    linarith [mul_le_mul_of_nonneg_right hl h.pos.le]
  have hb := sin_le_sin_of_le_of_le_pi_div_two
    (by linarith [pi_pos,h.pos] : -(π/2) ≤ 2*u) (by linarith [pi_pos]) ht
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [h.pos] : 0≤2*u) (by linarith [pi_pos]) ht
  rw [sin_pi_div_six] at hb
  rw [cos_pi_div_six] at hc
  have he : k*(1+cos (2*u))=(√2-1)*sin (2*u) := by
    rw [cos_two_mul,sin_two_mul]
    linear_combination (2*cos u)*h.slope
  have hh := mul_le_mul_of_nonneg_left (show 1.866≤1+cos (2*u) by
    linarith [root_three.1]) h.k_pos.le
  linarith only [hh,he,mul_le_mul_of_nonneg_left hb (show 0≤√(2:ℝ)-1 by linarith [root_gt]),root_lt]

#print axioms Phase.amplitude
#print axioms Phase.formula
#print axioms product_half
#print axioms Phase.shape_range
#print axioms Phase.slope_max
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s u k A : ℝ}

noncomputable def center (u : ℝ) (j : Fin L) := 2*((j.val:ℝ)+1)*u

theorem center_range (hu : 0<u) (j : Fin L) : 0≤center u j ∧ center u j≤sweep L u := by
  unfold center sweep
  have h : (j.val:ℝ)≤L := by exact_mod_cast j.isLt.le
  exact ⟨by positivity,by gcongr⟩

theorem component_difference (A k t u : ℝ) :
    (componentA A (t-u)-componentA A (t+u))^2+
    (componentB k (t-u)-componentB k (t+u))^2 =
    4*sin u^2*shape k A t := by
  simp only [componentA,componentB,sin_sub,sin_add,cos_sub,cos_add,shape]
  ring

noncomputable def profile (L : ℕ) (u k A : ℝ) :=
  modePath L u (componentA A) (componentB k)

theorem step_shape (c s u k A : ℝ) (j : Fin L) :
    lineCost c s (profile L u k A) (.inr j)=(√2*sin u)^2*shape k A (center u j) := by
  have he : bearing u u j.castSucc=center u j-u := by
    unfold bearing center
    rw [Fin.val_castSucc]
    ring
  have hf : bearing u u j.succ=center u j+u := by rw [bearing_step,he];ring
  simp only [lineCost,jump,profile,modePath,combine,curve,he,hf,component_difference]
  rw [mul_pow,sq_sqrt (by norm_num)]
  ring

theorem Phase.mode_costs (h : Phase L c s u k A) (hL : 2≤L) (b : Kind L) :
    (0.942*(√2*sin u))^2≤lineCost c s (profile L u k A) b ∧
      lineCost c s (profile L u k A) b≤(√2*sin u)^2 := by
  have hi : (0.942*(√2*sin u))^2 ≤ (√2*sin u)^2 := by
    rw [mul_pow]
    linarith only [sq_nonneg (√2*sin u)]
  rcases b with (_|_)|j
  · simp only [lineCost,profile,modePath,combine,curve,bearing_start,h.y0]
    exact ⟨hi,le_rfl⟩
  · simp only [lineCost,profile,normal,modePath,combine,curve,curve_end,h.tail,h.y0]
    exact ⟨hi,le_rfl⟩
  rw [step_shape,mul_pow 0.942]
  obtain ⟨ha,hb⟩ := center_range h.pos j
  obtain ⟨hl,hu⟩ := h.shape_range ha hb
  constructor
  · rw [mul_comm (0.942^2)]
    exact mul_le_mul_of_nonneg_left (by linarith [h.slope_max hL]) (sq_nonneg _)
  exact mul_le_of_le_one_right (sq_nonneg _) hu

theorem Phase.long_ratio (h : Phase L c s u k A) (hL : 2≤L) {v : Kind L → ℝ} {R : ℝ}
    (hv : Prices v) (hR : Floor c s v R) :
    0.9991*R ≤ waveValue L u := by
  have h0 := wave_pos h.pos h.uniform.max_step L
  by_cases hr : 0≤R
  · have he := clock_norm_test h.hc h.hs (simple_prices L) h.mode.lower h0.le
      h.mode.equality (by norm_num : (0:ℝ)<0.942)
      (mul_pos (by positivity : 0<√(2:ℝ)) h.base_sin) (h.mode_costs hL) hr hv hR
    linarith only [hr,he]
  linarith

#print axioms center_range
#print axioms component_difference
#print axioms step_shape
#print axioms Phase.mode_costs
#print axioms Phase.long_ratio
end ClockPrices

namespace ClockPrices
open Finset

open Real

noncomputable def radSum : ℝ := 1+√2+√3
noncomputable def fractionBest : ℝ := 10/((1+√2)*radSum)

theorem sum_range : 4.1462<radSum ∧ radSum<4.1463 := by
  unfold radSum
  constructor <;> linarith [root_gt,root_lt,root_three.1,root_three.2]

theorem sum_pos_real : 0<radSum := by unfold radSum;positivity

theorem rule_digits : 0.9990042250<fractionBest ∧ fractionBest<0.9990042251 := by
  have hl : 1.41421356237309504<√(2:ℝ) :=
    (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hh : √(2:ℝ)<1.41421356237309506 := by
    nlinarith [sq_sqrt (by norm_num : 0≤(2:ℝ))]
  have h0 : 4.1462643699419723<radSum := by
    unfold radSum
    linarith [root_three.1]
  have h1 : radSum<4.1462643699419724 := by
    unfold radSum
    linarith [root_three.2]
  have : 0<radSum := sum_pos_real
  rw [fractionBest,lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor
  · have he : (1+√(2:ℝ))*radSum≤(1+1.41421356237309506)*4.1462643699419724 := by gcongr
    linarith only [he]
  have he : (1+1.41421356237309504)*4.1462643699419723≤(1+√(2:ℝ))*radSum := by gcongr
  linarith only [he]

theorem coefficient_a : 3 ≤ 20*√2*√3*radSum-200 := by
  have he : 20*1.41421*1.73205*4.1462 ≤ 20*√2*√3*radSum := by
    have := sum_range.1
    have : 0<radSum := sum_pos_real
    gcongr <;> linarith [sum_range.1,root_gt,root_three.1]
  linarith only [he]

theorem coefficient_b : -5 ≤ 8*radSum^2-100*√2 := by
  nlinarith [root_lt,sum_range.1]

theorem bracket (x : ℝ) (hx : 0≤x) (hu : x≤0.3) :
    0≤x*((20*√2*√3*radSum-200)+(8*radSum^2-100*√2)*x) := by
  apply mul_nonneg hx
  linarith only [coefficient_a,mul_le_mul_of_nonneg_right coefficient_b hx,hu]

#print axioms sum_range
#print axioms sum_pos_real
#print axioms rule_digits
#print axioms coefficient_a
#print axioms coefficient_b
#print axioms bracket
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {z t x : ℝ}

theorem step_circle (h : 1-z^2=(1-t)*(1+√2*t)) :
    (2*√2*t-(√2-1))^2=3+4*√2*((z-√2/2)^2+√2*(z-√2/2)) := by
  linear_combination (4*√2)*h + (1+√2)*sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem residual_poly (x y : ℝ) (h : y^2=3+4*√2*(x^2+√2*x)) :
    (5*√3+2*√2*radSum*x)^2-(5*y)^2 =
      x*((20*√2*√3*radSum-200)+(8*radSum^2-100*√2)*x) := by
  linear_combination -25*h + 25*sq_sqrt (by norm_num : (0:ℝ)≤3)+
    (4*radSum^2*x^2-100*x)*sq_sqrt (by norm_num : (0:ℝ)≤2)

theorem step_compare (hz : √2/2≤z) (hu : z≤1) (h : 1-z^2=(1-t)*(1+√2*t)) :
    10*(1+√2*t) ≤ (3+2*√2*z)*radSum := by
  have ha := sub_nonneg.mpr hz
  have hb := bracket _ ha (by linarith [root_gt])
  have he := residual_poly _ _ (step_circle h)
  have sp := sum_pos_real
  have h0 : 5*(2*√2*t-(√2-1)) ≤ 5*√3+2*√2*radSum*(z-√2/2) :=
    le_of_sq_le_sq (by linarith only [he,hb]) (by positivity)
  have hh : 5*√3+2*√2*radSum*(z-√2/2)=
      (3+2*√2*z)*radSum-5*(1+√2) := by
    unfold radSum
    linear_combination -(1+√2+√3)*sq_sqrt (by norm_num : (0:ℝ)≤2)
  linarith only [hh,h0]

theorem phase_price_ratio (hz : √2/2≤z) (hu : z≤1) (h : 1-z^2=(1-t)*(1+√2*t))
    (ht : t≤1) : fractionBest*((1-z^2)/(3+2*√2*z))≤(1-t)/(1+√2) := by
  have hs := sum_pos_real
  have hp : 0<z := lt_of_lt_of_le (by positivity) hz
  rw [fractionBest,h]
  field_simp
  linarith only [mul_le_mul_of_nonneg_left (step_compare hz hu h) (sub_nonneg.mpr ht)]

#print axioms step_circle
#print axioms residual_poly
#print axioms step_compare
#print axioms phase_price_ratio
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s u k A : ℝ}
variable {δ a : ℝ}

theorem Phase.one_relation (h : Phase 1 (cos δ) s u k A) :
    1-cos (δ/2)^2=(1-cos (2*u))*(1+√2*cos (2*u)) := by
  have he := h.endAngle
  have eb : sweep 1 u=2*(2*u) := by unfold sweep;norm_num;ring
  rw [eb,cos_two_mul,sin_two_mul,sin_two_mul] at he
  have hz : cos δ=2*cos (δ/2)^2-1 := by
    rw [←cos_two_mul,show 2*(δ/2)=δ by ring]
  linarith only [he,hz,congrArg (fun z => 4*sin u*cos (2*u)*z) h.slope,
    congrArg (fun z => (2*(√2-1)*cos (2*u))*z) (half_angle u)]

theorem cos_half_bounds (hp : 0<δ) (hb : δ≤π/2) : √2/2≤cos (δ/2) ∧ cos (δ/2)≤1 := by
  refine ⟨?_,cos_le_one _⟩
  rw [←cos_pi_div_four]
  exact cos_le_cos_of_nonneg_of_le_pi (by linarith) (by linarith [pi_pos]) (by linarith)

theorem Balanced.one_value (h : Balanced 1 δ a u) (hp : 0<δ) (hb : δ≤π/2) :
    sin u^2=(1-cos (δ/2)^2)/(3+2*√2*cos (δ/2)) := by
  have ha : δ/2-u=a := by
    have he := h.total
    norm_num at he
    linarith
  have ht : sin (δ/2)*cos u=(√2+cos (δ/2))*sin u := by
    have he := h.tie
    rw [←ha,sin_sub] at he
    linarith only [he]
  have he := congrArg (fun z => z^2) ht
  simp only [mul_pow] at he
  rw [sin_sq (δ/2),show cos u^2=1-sin u^2 by linarith [sin_sq_add_cos_sq u]] at he
  have hz : 0<cos (δ/2) := lt_of_lt_of_le (by positivity) (cos_half_bounds hp hb).1
  rw [eq_div_iff (by positivity)]
  linarith only [he,congrArg (fun z => z*sin u^2) (sq_sqrt (by norm_num : (0:ℝ)≤2))]

theorem Phase.one_ratio (h : Phase 1 (cos δ) (sin δ) u k A) (hp : 0<δ) (hb : δ≤π/2)
    {v : Kind 1 → ℝ} {R : ℝ} (hv : Prices v) (hR : Floor (cos δ) (sin δ) v R) :
    fractionBest * R ≤ waveValue 1 u := by
  obtain ⟨z,t,ht⟩ := exists_balanced (UniformAngle.standard 1 hp hb)
  have he := ht.cap hv hR
  rw [ht.one_value hp hb] at he
  norm_num at he
  have hs : 0≤fractionBest := by linarith [rule_digits.1]
  have hz := cos_half_bounds hp hb
  rw [waveValue,Nat.cast_one]
  exact le_trans (mul_le_mul_of_nonneg_left (by linarith only [he] :
    R≤(1-cos (δ/2)^2)/(3+2*√2*cos (δ/2))) hs)
    (phase_price_ratio hz.1 hz.2 h.one_relation (cos_le_one _))

#print axioms Phase.one_relation
#print axioms cos_half_bounds
#print axioms Balanced.one_value
#print axioms Phase.one_ratio
end ClockPrices

namespace ClockPrices
open Finset

open Real Matrix
variable {L : ℕ} {c s u k A : ℝ}
variable {δ R : ℝ} {v : Kind L → ℝ}

theorem Phase.exact (h : Phase L c s u k A) (hr : Floor c s (simple L) R) :
    R≤waveValue L u := by
  let x := profile L u k A
  have hp : 0<x ⬝ᵥ x := by
    rw [history_norm]
    refine sum_pos (fun i _ => ?_) univ_nonempty
    exact add_pos (sq_pos_of_pos (h.mode.left i)) (sq_pos_of_pos (h.mode.right i))
  exact le_of_mul_le_mul_right ((hr x).trans_eq h.mode.equality.symm) hp

theorem Phase.orthogonal_value (h : Phase 1 (cos (π/2)) (sin (π/2)) u k A) :
    waveValue 1 u=fractionBest*(1/10) := by
  have he := h.one_relation
  have hb : π/2/2=π/4 := by ring
  rw [hb,cos_pi_div_four] at he
  have hs := step_circle he
  have ht : 2*u≤π/4 := by
    have he' := h.top
    unfold sweep at he'
    norm_num at he'
    linarith
  have hc := cos_le_cos_of_nonneg_of_le_pi (by linarith [h.pos] : 0≤2*u)
    (by linarith [pi_pos]) ht
  rw [cos_pi_div_four] at hc
  have hy : 2*√2*cos (2*u)-(√2-1)=√3 := by
    simp only [sub_self,mul_zero,add_zero] at hs
    have hp : 0<2*√2*cos (2*u)-(√2-1) := by
      linarith only [mul_le_mul_of_nonneg_left hc (show 0≤√(2:ℝ) by positivity),
        sq_sqrt (by norm_num : (0:ℝ)≤2),root_lt]
    nlinarith [sq_sqrt (by norm_num : (0:ℝ)≤3),sqrt_nonneg (3:ℝ)]
  have hz : radSum=2*(1+√2*cos (2*u)) := by unfold radSum;linarith only [hy]
  have hh := sum_pos_real
  rw [waveValue,Nat.cast_one,fractionBest]
  field_simp
  rw [hz]
  linarith only [he,sq_sqrt (by norm_num : (0:ℝ)≤2)]

theorem simple_guarantee (hl : 1≤L) (hp : 0<δ) (hb : δ≤π/2)
    (hv : Prices v) (hR : Floor (cos δ) (sin δ) v R) :
    Floor (cos δ) (sin δ) (simple L) (fractionBest*R) := by
  obtain ⟨u,k,A,h⟩ := phase_exists L (angle_cos hp hb) (angle_sin hp hb)
    (by rw [add_comm,sin_sq_add_cos_sq])
  have he : fractionBest*R≤waveValue L u := by
    by_cases h1 : L=1
    · subst L
      exact h.one_ratio hp hb hv hR
    by_cases h0 : 0≤R
    · exact (mul_le_mul_of_nonneg_right (by linarith [rule_digits.2] :
        fractionBest≤0.9991) h0).trans (h.long_ratio (by omega) hv hR)
    exact (mul_nonpos_of_nonneg_of_nonpos (by linarith [rule_digits.1]) (le_of_not_ge h0)).trans
      (wave_pos h.pos h.uniform.max_step L).le
  intro x
  exact (mul_le_mul_of_nonneg_right he (show 0≤x ⬝ᵥ x from sum_nonneg fun _ _ => mul_self_nonneg _)).trans (h.mode.lower x)

def UniversalFraction (b : ℝ) := ∀ (L : ℕ) (δ : ℝ) (v : Kind L → ℝ) (R : ℝ),
    1≤L → 0<δ → δ≤π/2 → Prices v → Floor (cos δ) (sin δ) v R →
      Floor (cos δ) (sin δ) (simple L) (b*R)

theorem sharp_guarantee : IsGreatest {b : ℝ | UniversalFraction b} fractionBest := by
  refine ⟨fun _ _ _ _ => simple_guarantee,?_⟩
  intro b hb
  obtain ⟨u,k,A,h⟩ := phase_exists 1 (angle_cos pi_div_two_pos le_rfl)
    (angle_sin pi_div_two_pos le_rfl) (by rw [add_comm,sin_sq_add_cos_sq])
  have he := h.exact (hb 1 (π/2) _ (1/10) le_rfl pi_div_two_pos le_rfl first_lower.1
    (by simpa using first_lower.2))
  rw [h.orthogonal_value] at he
  linarith only [he]

#print axioms Phase.exact
#print axioms Phase.orthogonal_value
#print axioms simple_guarantee
#print axioms sharp_guarantee
end ClockPrices

namespace ClockPrices
open Finset

open Real
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {P Q : E →ₗ[ℝ] E} {c s : ℝ} {p q u : E}
  {L : ℕ} {w : Kind L → ℝ} {r : ℝ}

theorem fixed_price_rule [FiniteDimensional ℝ E] (hp : Splits P) (hq : Splits Q)
    (ha : Occupied P) (hb : Occupied Q) (hl : 1≤L)
    (hw : Prices w) (hr : DataFloor P Q w r) :
    Prices (simple L) ∧ DataFloor P Q (simple L) (fractionBest*r) := by
  refine ⟨simple_prices L,?_⟩
  by_cases hd : DisjointEnds P Q
  · obtain ⟨δ,v,z,h0,h1,g,h⟩ := principal hp hq ha hb hd
    exact (plane_iff g h (simple_prices L)).mpr
      (simple_guarantee hl h0 h1 hw ((plane_iff g h hw).mp hr))
  exact trivial_floor P Q (simple_prices L) (mul_nonpos_of_nonneg_of_nonpos
    (by linarith [rule_digits.1]) ((shared_floor hd hw).mp hr))

theorem fixed_rule_orthogonal (hp : Separation P Q 0 1) (h : PairAt P Q 0 p q) :
    DataFloor P Q (stepOne (3/10) (2/5)) (1/10) ∧
    DataFloor P Q (simple 1) (fractionBest*(1/10)) ∧
    (∀ (w : Kind 1 → ℝ) r,Prices w → DataFloor P Q w r → r≤1/10) ∧
    (∀ r,DataFloor P Q (simple 1) r → r≤fractionBest*(1/10)) := by
  obtain ⟨u,k,A,hf⟩ := phase_exists 1 (angle_cos pi_div_two_pos le_rfl)
    (angle_sin pi_div_two_pos le_rfl) (by rw [add_comm,sin_sq_add_cos_sq])
  have hv := hf.mode.lower
  rw [hf.orthogonal_value,cos_pi_div_two,sin_pi_div_two] at hv
  refine ⟨(plane_iff hp h first_lower.1).mpr first_lower.2,
    (plane_iff hp h (simple_prices 1)).mpr hv,fun _ _ hw hr =>
      first_upper hw ((plane_iff hp h hw).mp hr),?_⟩
  intro r hr
  rw [←hf.orthogonal_value]
  apply hf.exact
  simpa using (plane_iff hp h (simple_prices 1)).mp hr

#print axioms fixed_price_rule
#print axioms fixed_rule_orthogonal
end ClockPrices

