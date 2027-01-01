import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring

/- Two coordinates record membership in the A and B masks of a row.
The ten states describe the past on the two memory letters. -/
namespace Access
abbrev Bit := ZMod 2
abbrev Color := Bit × Bit
def detC (x y : Color) : Bit := x.1*y.2+x.2*y.1

theorem twice (a : Bit) : a+a=0 := by
  rw [← two_mul, show (2:Bit)=0 by decide,zero_mul]

theorem twiceC (x : Color) : x+x=0 := Prod.ext (twice _) (twice _)
theorem swap_det (x y : Color) : detC x y = detC y x := by
  unfold detC
  ring

theorem same_det (x : Color) : detC x x=0 := by
  unfold detC
  rw [mul_comm x.2,twice]

theorem plus_det (x y z : Color) : detC (x+y) z=detC x z+detC y z := by
  simp only [detC,Prod.fst_add,Prod.snd_add]
  ring

theorem det_plus (x y z : Color) : detC x (y+z)=detC x y+detC x z := by
  simp only [detC,Prod.fst_add,Prod.snd_add]
  ring

abbrev Ink := Fin 4
abbrev State := Fin 10

def ink (i : Ink) : Color :=
  ((if i=1 ∨ i=3 then 1 else 0), (if i=2 ∨ i=3 then 1 else 0))

def arms (s : State) : Ink × Ink :=
  match s.val with
  | 0 => (0,0)
  | 1 => (1,0)
  | 2 => (2,0)
  | 3 => (3,0)
  | 4 => (1,1)
  | 5 => (2,2)
  | 6 => (3,3)
  | 7 => (1,2)
  | 8 => (1,3)
  | _ => (2,3)

def mass (k : Ink) : ℕ := if k=0 then 0 else 1
def width (s : State) : ℕ := mass (arms s).1+mass (arms s).2
def center (s : State) : Color := ink (arms s).1+ink (arms s).2
def born (s : State) : ℕ := if 7≤s.val then 1 else 0
def count (s : State) (x y c : Ink) : ℕ :=
  let b : Ink → ℕ := fun a => if a=c then 1 else 0
  b (arms s).1+b (arms s).2+b x+b y

def uneven (n : ℕ) : ℕ := n%2
def validCounts (a b c : ℕ) : Bool :=
  decide ((a+b+c≤3 ∧ (a+b=0 ∨ a+c=0 ∨ b+c=0)) ∨
    (uneven a+uneven b+uneven c=2 ∧ a+b≤3 ∧ b+c≤3 ∧ a+c≤3))
def lastState (a b c : ℕ) : State :=
  if a+b+c=0 then 0 else
  if a+b=0 then if uneven c=1 then 3 else 6 else
  if a+c=0 then if uneven b=1 then 2 else 5 else
  if b+c=0 then if uneven a=1 then 1 else 4 else
  if uneven c=0 then 7 else if uneven b=0 then 8 else 9

def allowed (s : State) (x y : Ink) : Bool :=
  validCounts (count s x y 1) (count s x y 2) (count s x y 3)
def step (s : State) (x y : Ink) : State :=
  lastState (count s x y 1) (count s x y 2) (count s x y 3)
def unitBill (s : State) (x y : Ink) : ℕ :=
  if width s+mass x+mass y≥3 then 1 else 0

theorem born_limit (s : State) : born s ≤ 1 := by unfold born; split <;> omega

theorem before_nonzero (s : State) : born s=1 → center s ≠ 0 := by
  fin_cases s <;> decide

theorem mask_cost (a b c : ℕ) (ok : validCounts a b c=true) (hi : 3≤a+b+c) :
    a+b=3 ∨ a+c=3 ∨ b+c=3 := by
  unfold validCounts uneven at ok
  have h := of_decide_eq_true ok
  omega

#print axioms twice
#print axioms twiceC
#print axioms swap_det
#print axioms same_det
#print axioms plus_det
#print axioms det_plus
#print axioms born_limit
#print axioms before_nonzero
#print axioms mask_cost
end Access



namespace Access

def localLaw (s : State) (x y : Ink) : Prop :=
  let t := step s x y
  let m := center s
  let charge := unitBill s x y
  allowed s x y=true →
  center t=m+ink x+ink y ∧
  born s ≤ born t ∧
  width s+mass x+mass y=width t+2*charge ∧
  ((born t-born s:ℕ) : Bit)=detC m (ink x)+detC m (ink y)+detC (ink x) (ink y) ∧
  (charge=1 → count s x y 1+count s x y 2+count s x y 3≥3) ∧
  (born s=1 → (x≠0 ∨ y≠0) → charge=1) ∧
  (born s=1 → ink x=ink y → ink x=0 ∨ ink x=m) ∧
  (born t=0 → detC m (ink x)=0 ∧ detC m (ink y)=0 ∧ detC (ink x) (ink y)=0) ∧
  (born t-born s=1 → (x=0 ∨ y=0) ∨ (ink x≠0 ∧ ink y≠0 ∧ ink x≠ink y ∧ m=0))

instance (s : State) (x y : Ink) : Decidable (localLaw s x y) := by
  unfold localLaw
  dsimp only
  refine @forall_prop_decidable _ _ ?_ ?_
  · infer_instance
  · intro _
    refine @instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ (@instDecidableAnd _ _ ?_ ?_)))
    all_goals infer_instance

theorem local_law (s : State) (x y : Ink) : localLaw s x y := by
  fin_cases s <;> fin_cases x <;> fin_cases y <;> decide +kernel

#print axioms local_law
end Access


/- Prefix trajectories, charged costs and parity on each row. -/
namespace Access
open Finset

structure Path (n : ℕ) where
  s : ℕ → State
  x : ℕ → Ink
  y : ℕ → Ink
  start : s 0=0
  finish : s n=7
  live : ∀ j < n, allowed (s j) (x j) (y j)=true
  update : ∀ j < n, s (j+1)=step (s j) (x j) (y j)

variable {n : ℕ}
def growth (a : Path n) (j : ℕ) := born (a.s (j+1))-born (a.s j)
def bill (a : Path n) (j : ℕ) := unitBill (a.s j) (a.x j) (a.y j)
def spot (a : Path n) (j : ℕ) := mass (a.x j)+mass (a.y j)
def firstAxis (a : Path n) (j : ℕ) := ink (a.x j)
def secondAxis (a : Path n) (j : ℕ) := ink (a.y j)
def midpoint (a : Path n) (j : ℕ) := center (a.s j)
def edge (u v m : Color) := detC m u+detC m v+detC u v

theorem path_step (a : Path n) (j : ℕ) (hj : j<n) :
    midpoint a (j+1)=midpoint a j+firstAxis a j+secondAxis a j ∧
    born (a.s j) ≤ born (a.s (j+1)) ∧
    width (a.s j)+spot a j=width (a.s (j+1))+2*bill a j ∧
    (growth a j : Bit)=edge (firstAxis a j) (secondAxis a j) (midpoint a j) := by
  unfold midpoint firstAxis secondAxis growth spot bill edge
  rw [a.update j hj,← Nat.add_assoc]
  have h := local_law (a.s j) (a.x j) (a.y j) (a.live j hj)
  exact ⟨h.1,h.2.1,h.2.2.1,h.2.2.2.1⟩

theorem path_paid (a : Path n) (j : ℕ) (hj : j<n) (old : born (a.s j)=1)
    (touch : firstAxis a j≠0 ∨ secondAxis a j≠0) : bill a j=1 := by
  apply (local_law (a.s j) (a.x j) (a.y j) (a.live j hj)).2.2.2.2.2.1 old
  unfold firstAxis secondAxis at touch
  have empty : ink 0=0 := by decide
  exact touch.imp (fun f h => f (h.symm ▸ empty)) (fun f h => f (h.symm ▸ empty))

theorem path_cost (a : Path n) (t : ℕ) (ht : t≤n) :
    (∑ j ∈ range t, spot a j) =
      width (a.s t)+2*∑ j ∈ range t, bill a j := by
  induction t with
  | zero => simp [a.start]; decide
  | succ t ih =>
    rw [sum_range_succ,sum_range_succ,ih (by omega)]
    have e := (path_step a t ht).2.2.1
    omega

theorem exact_cost (a : Path n) :
    (∑ j ∈ range n, spot a j) = 2+2*∑ j ∈ range n, bill a j := by
  rw [path_cost a n le_rfl,a.finish]
  rfl

theorem birth_count (a : Path n) (t : ℕ) (ht : t≤n) :
    (∑ j ∈ range t, growth a j) = born (a.s t) := by
  induction t with
  | zero => simp [a.start]; decide
  | succ t ih =>
    rw [sum_range_succ,ih (by omega)]
    unfold growth
    have h := (path_step a t ht).2.1
    omega

theorem birth_once (a : Path n) : (∑ j ∈ range n, growth a j) = 1 := by
  rw [birth_count a n le_rfl,a.finish]
  rfl

theorem center_sum (a : Path n) (t : ℕ) (ht : t≤n) :
    midpoint a t = ∑ j ∈ range t, (firstAxis a j+secondAxis a j) := by
  induction t with
  | zero => simp [midpoint,a.start]; decide
  | succ t ih =>
    rw [(path_step a t ht).1,sum_range_succ,ih (by omega),add_assoc]

#print axioms path_step
#print axioms path_paid
#print axioms path_cost
#print axioms exact_cost
#print axioms birth_count
#print axioms birth_once
#print axioms center_sum
end Access


namespace Access
open Finset
variable {n : ℕ}

/- Columns are indexed first by site and then by one of the two letters.
Use a dot pairing of different columns, after identifying the rows
with the logical two-dimensional symplectic blocks. -/
def column (p : Path n) (j : ℕ) (c : Bool) :=
  if c then firstAxis p j else secondAxis p j

structure Square (n : ℕ) where
  row : Fin n → Path n
  cross : ∀ j < n, ∀ k < n, ∀ a b : Bool,
    (j≠k ∨ a≠b) →
    (∑ i, detC (column (row i) j a) (column (row i) k b))=1

theorem det_sum {ι : Type} (c : ι → Color) (s : Finset ι) (z : Color) :
    detC (∑ i ∈ s, c i) z = ∑ i ∈ s, detC (c i) z := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [detC]
  | @insert a s ha ih => rw [sum_insert ha,sum_insert ha,plus_det,ih]

theorem old_cancel (A : Square n) (j : ℕ) (hj : j<n) (u : Bool) :
    (∑ i, detC (midpoint (A.row i) j) (column (A.row i) j u))=0 := by
  simp_rw [center_sum _ j hj.le,det_sum,plus_det]
  rw [sum_comm]
  refine sum_eq_zero fun t ht => ?_
  have h : t<j := mem_range.mp ht
  rw [sum_add_distrib]
  change (∑ i, detC (column (A.row i) t true) (column (A.row i) j u)) +
    (∑ i, detC (column (A.row i) t false) (column (A.row i) j u)) = _
  rw [A.cross _ (h.trans hj) _ hj _ _ (Or.inl h.ne),
      A.cross _ (h.trans hj) _ hj _ _ (Or.inl h.ne),twice]

def births (A : Square n) (j : ℕ) := ∑ i, growth (A.row i) j

theorem birth_bit (A : Square n) (j : ℕ) (hj : j<n) : (births A j : Bit)=1 := by
  unfold births
  rw [Nat.cast_sum]
  simp_rw [fun i => (path_step (A.row i) j hj).2.2.2,edge]
  rw [sum_add_distrib,sum_add_distrib]
  have h := A.cross j hj j hj true false (Or.inr (by decide))
  have a := old_cancel A j hj true
  have b := old_cancel A j hj false
  simp only [column,ite_true,Bool.false_eq_true,ite_false] at h a b
  rw [a,b,h,zero_add,zero_add]

theorem births_pos (A : Square n) (j : ℕ) (hj : j<n) : 1≤births A j := by
  by_contra! h
  have f := birth_bit A j hj
  rw [show births A j=0 by omega, Nat.cast_zero] at f
  exact zero_ne_one f

theorem births_total (A : Square n) : ∑ j ∈ range n, births A j=n := by
  unfold births
  rw [sum_comm]
  simp [birth_once]

theorem one_per_site (A : Square n) (j : ℕ) (hj : j<n) : births A j=1 := by
  by_contra h
  have lt : ∑ _ ∈ range n, (1:ℕ) < ∑ i ∈ range n, births A i := by
    apply sum_lt_sum
    · intro i hi
      exact births_pos A i (mem_range.mp hi)
    · exact ⟨j,mem_range.mpr hj, lt_of_le_of_ne (births_pos A j hj) (Ne.symm h)⟩
  simp [births_total] at lt

theorem active_count (A : Square n) (t : ℕ) (ht : t≤n) :
    (∑ i, born ((A.row i).s t))=t := by
  simp_rw [← birth_count _ t ht]
  rw [sum_comm]
  change ∑ j ∈ range t, births A j = _
  have e : ∀ j ∈ range t, births A j=1 :=
    fun j hj => one_per_site A j (lt_of_lt_of_le (mem_range.mp hj) ht)
  rw [sum_congr rfl e]
  simp

#print axioms det_sum
#print axioms old_cancel
#print axioms birth_bit
#print axioms births_pos
#print axioms births_total
#print axioms one_per_site
#print axioms active_count
end Access


namespace Access
/- A bound in integer arithmetic, valid at all sizes. Total cost has been
doubled to avoid rounding issues. A mark charges the length of its past. -/

inductive BatchFloor : ℕ → ℕ → Prop
| first (b w : ℕ) (all : b*b ≤ w+b) : BatchFloor b w
| split {t c : ℕ} (base : BatchFloor t c) (b w : ℕ)
    (last : c+2*t+b*b ≤ w+b) : BatchFloor (t+1+b) w

def discount (L : ℕ) := L*(L+1)*(L+5)
theorem discount_succ (L : ℕ) :
    discount (L+1)=discount L+3*(L+1)*(L+4) := by unfold discount; ring

theorem adjacent_prod (u v : ℕ) :
    2*u*v+v ≤ v*v+u*(u+1) := by
  by_cases h : u<v
  · have h1 := Nat.mul_le_mul_left u (show u+1 ≤ v from h)
    have h2 := Nat.mul_le_mul_left v (show u+1 ≤ v from h)
    nlinarith
  · have h1 := Nat.mul_le_mul_left u (show v ≤ u from by omega)
    have h2 := Nat.mul_le_mul_left v (show v ≤ u from by omega)
    nlinarith

theorem empty_floor {b w : ℕ} (h : b*b ≤ w+b) (L : ℕ) :
    6*L*b ≤ 3*w+discount L := by
  unfold discount
  nlinarith [adjacent_prod L b, Nat.mul_le_mul_left (L*(L+1)) (show 3≤L+5 by omega)]

theorem paid_floor {t c b w : ℕ} (L : ℕ) (base : 6*L*t ≤ 3*c+discount L)
    (last : c+2*t+b*b ≤ w+b) :
    6*(L+1)*(t+1+b) ≤ 3*w+discount (L+1) := by
  rw [discount_succ]
  nlinarith [adjacent_prod (L+1) b]

theorem integer_floor {n w : ℕ} (h : BatchFloor n w) (L : ℕ) :
    6*L*n ≤ 3*w+discount L := by
  induction h generalizing L with
  | first _ _ h => exact empty_floor h L
  | split _ b w last ih =>
    cases L with
    | zero => simp
    | succ L => exact paid_floor L (ih L) last

theorem leading_floor {n w : ℕ} (h : BatchFloor n w) (hn : 0<n) :
    (2:ℝ)/3*n*Real.sqrt (2*n) ≤ w/2+6*n := by
  let x := Real.sqrt (2*(n:ℝ))
  let L := ⌊x⌋₊
  have eq : x^2=2*n := Real.sq_sqrt (by positivity)
  have non : 0≤x := Real.sqrt_nonneg _
  have low : ↑L≤x := Nat.floor_le non
  have high : x≤↑L+1 := (Nat.lt_floor_add_one x).le
  have ni : (1:ℝ)≤n := by exact_mod_cast hn
  have cb : x≤2*n := by nlinarith [sq_nonneg (x-1)]
  have h1 := integer_floor h L
  unfold discount at h1
  have h2 : (6:ℝ)*L*n ≤ 3*w+L*((L:ℝ)+1)*(L+5:ℝ) := by exact_mod_cast h1
  have h3 : (L:ℝ)*(L+1:ℝ)*(L+5:ℝ) ≤ x*(x+1)*(x+5) := by gcongr
  have h4 : x*(x+1)*(x+5) ≤ 2*n*x+22*n := by
    nlinarith [congrArg (fun e : ℝ => e*x) eq]
  change 2/3*(n:ℝ)*x ≤ _
  nlinarith [mul_le_mul_of_nonneg_right high (show (0:ℝ) ≤ n by positivity)]

#print axioms discount_succ
#print axioms adjacent_prod
#print axioms empty_floor
#print axioms paid_floor
#print axioms integer_floor
#print axioms leading_floor
end Access


/- There are 2t prefix columns and t active rows. The off-diagonal
matrix of ones is its own inverse over the binary field. -/
namespace Access
open Finset
abbrev Site (t : ℕ) := Fin t × Bool
abbrev Block (t : ℕ) := Fin t → Color
def form {t : ℕ} (x y : Block t) : Bit := ∑ i, detC (x i) (y i)

variable {t : ℕ}
def shiftAll (u : Site t → Bit) : Site t → Bit := fun j => (∑ i, u i)+u j

theorem wash (x : Bit) : (∑ _ : Site t, x)=0 := by
  rw [Fintype.sum_prod_type]
  apply sum_eq_zero
  intro i _
  rw [Fintype.sum_bool,twice]

theorem undo_shift (w : Site t → Bit) : shiftAll (shiftAll w)=w := by
  ext j
  simp only [shiftAll,sum_add_distrib,wash,zero_add,← add_assoc,twice]

def responses (U : Site t → Block t) (v : Block t) (j : Site t) : Bit := form v (U j)

def synth (U : Site t → Block t) (w : Site t → Bit) : Block t :=
  fun k => ∑ i, (w i*(U i k).1,w i*(U i k).2)

theorem scalar_form (x y : Color) (w : Bit) :
    detC (w*x.1,w*x.2) y=w*detC x y := by simp only [detC]; ring

theorem readout (U : Site t → Block t)
    (cl : ∀ i j : Site t, i≠j → form (U i) (U j)=1) (w : Site t → Bit) :
    responses U (synth U w)=shiftAll w := by
  funext j
  unfold responses synth shiftAll form
  simp_rw [det_sum,scalar_form]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have ev : ∀ i, w i*(∑ k,detC (U i k) (U j k))=w i+(if i=j then w i else 0) := by
    intro i
    by_cases h : i=j
    · subst i
      simp [same_det,twice]
    · change w i*form (U i) (U j)=_
      rw [ite_eq_right h, cl i j h, mul_one, add_zero]
  simp_rw [ev]
  rw [sum_add_distrib,sum_ite_eq']
  simp

theorem uniqueness (U : Site t → Block t)
    (cl : ∀ i j : Site t, i≠j → form (U i) (U j)=1) :
    Function.Injective (responses U) := by
  apply Function.Bijective.injective
  apply (Fintype.bijective_iff_surjective_and_card _).mpr
  constructor
  · intro w
    exact ⟨synth U (shiftAll w),(readout U cl _).trans (undo_shift w)⟩
  · simp only [Block,Site,Color,Fintype.card_fun,Fintype.card_prod,
      Fintype.card_fin,Fintype.card_bool]
    rw [← sq,← pow_mul,Nat.mul_comm 2 t]

theorem sum_response (U : Site t → Block t)
    (cl : ∀ i j : Site t, i≠j → form (U i) (U j)=1) :
    responses U (fun k => ∑ i, U i k) = fun _ => 1 := by
  have h := readout U cl (fun _ => 1)
  unfold synth shiftAll at h
  simpa only [one_mul,Prod.mk.eta,wash,zero_add] using h

#print axioms wash
#print axioms undo_shift
#print axioms scalar_form
#print axioms readout
#print axioms uniqueness
#print axioms sum_response
end Access


namespace Access

def dir (s : State) := ink (arms s).1
def thin (u v : Color) : Prop := u=0 ∨ u=v
instance (u v : Color) : Decidable (thin u v) := by unfold thin; infer_instance

theorem retained (s : State) (x y : Ink) :
    allowed s x y=true → born (step s x y)=0 →
    thin (dir s) (dir (step s x y)) ∧ thin (ink x) (dir (step s x y)) ∧
      thin (ink y) (dir (step s x y)) := by
  fin_cases s <;> fin_cases x <;> fin_cases y <;> decide +kernel

theorem two_fresh (s : State) (x y : Ink) :
    allowed s x y=true → born s=0 → born (step s x y)=1 → x≠0 → y≠0 →
    thin (dir s) (center (step s x y)) ∧
      detC (dir s) (ink x)=detC (dir s) (ink y) := by
  fin_cases s <;> fin_cases x <;> fin_cases y <;> decide +kernel

theorem full_touch (s : State) (x y : Ink) :
    allowed s x y=true → born s=1 →
      (ink x=0 ∧ ink y=0) ∨ mass x+mass y=2 := by
  fin_cases s <;> fin_cases x <;> fin_cases y <;> decide +kernel

theorem thin_trans {a b c : Color} (p : thin a b) (q : thin b c) : thin a c := by
  rcases p with h|h
  · exact Or.inl h
  · exact h.symm ▸ q

theorem thin_zero {a b m : Color} (p : thin a m) (q : thin b m) : detC a b=0 := by
  rcases p with rfl|rfl <;> rcases q with rfl|rfl <;> simp [detC]
  rw [mul_comm,twice]

variable {n : ℕ}

theorem past_thin (p : Path n) (t : ℕ) (ht : t≤n) (pre : born (p.s t)=0)
    (j : ℕ) (hj : j<t) (a : Bool) :
    thin (column p j a) (dir (p.s t)) := by
  induction t with
  | zero => omega
  | succ t ih =>
    have h : t<n := ht
    have b : born (p.s t)=0 := Nat.eq_zero_of_le_zero ((path_step p t h).2.1.trans_eq pre)
    rw [p.update t h] at pre ⊢
    have law := retained _ _ _ (p.live t h) pre
    rcases (Nat.lt_succ_iff.mp hj).eq_or_lt with eq|lt
    · subst j
      cases a
      · exact law.2.2
      · exact law.2.1
    · exact thin_trans (ih h.le b lt) law.1

theorem silent_past (p : Path n) (t : ℕ) (ht : t≤n) (pre : born (p.s t)=0)
    (j k : ℕ) (hj : j<t) (hk : k<t) (a b : Bool) :
    detC (column p j a) (column p k b)=0 :=
  thin_zero (past_thin p t ht pre j hj a) (past_thin p t ht pre k hk b)

def regular (p : Path n) (j : ℕ) := p.x j≠0 ∧ p.y j≠0
instance (p : Path n) (j : ℕ) : Decidable (regular p j) := by unfold regular; infer_instance

theorem even_past (p : Path n) (t : ℕ) (ht : t<n)
    (pre : born (p.s t)=0) (post : born (p.s (t+1))=1) (ev : regular p t)
    (j : ℕ) (hj : j<t) (a : Bool) :
    thin (column p j a) (midpoint p (t+1)) ∧
    detC (firstAxis p t) (column p j a)=detC (secondAxis p t) (column p j a) := by
  have old := past_thin p t ht.le pre j hj a
  rw [p.update t ht] at post
  have cur := two_fresh _ _ _ (p.live t ht) pre post ev.1 ev.2
  constructor
  · unfold midpoint
    rw [p.update t ht]
    exact thin_trans old cur.1
  · rw [swap_det,swap_det (secondAxis p t)]
    rcases old with z|z
    · simp [z,detC]
    · rw [z]
      exact cur.2

#print axioms retained
#print axioms two_fresh
#print axioms full_touch
#print axioms thin_trans
#print axioms thin_zero
#print axioms past_thin
#print axioms silent_past
#print axioms even_past
end Access


namespace Access
open Finset
variable {n : ℕ}
theorem rank_rise (p : Path n) (j t : ℕ) (hj : j≤t) (ht : t≤n) :
    born (p.s j)≤born (p.s t) := by
  rw [← birth_count p t ht,← birth_count p j (hj.trans ht)]
  exact sum_le_sum_of_subset (range_mono hj)

theorem jump_exists (A : Square n) (j : Fin n) :
    ∃ i, growth (A.row i) j.val>0 := by
  by_contra! h
  have z : births A j.val=0 :=
    sum_eq_zero fun i _ => Nat.eq_zero_of_le_zero (h i)
  have := one_per_site A j.val j.isLt
  omega

theorem rank_edges (p : Path n) {j : ℕ} (h : 0<growth p j) :
    born (p.s j)=0 ∧ born (p.s (j+1))=1 := by
  have := born_limit (p.s (j+1))
  unfold growth at h
  omega

theorem earlier_jump (p : Path n) (j k : Fin n) (lt : j<k)
    (a : 0<growth p j.val) (b : 0<growth p k.val) : False := by
  have h := rank_rise p _ _ (show j.val+1≤k.val from lt) k.isLt.le
  rw [(rank_edges p a).2,(rank_edges p b).1] at h
  omega

noncomputable def bySite (A : Square n) : Fin n ≃ Fin n :=
  let f := fun j : Fin n => Classical.choose (jump_exists A j)
  have good : ∀ j, growth (A.row (f j)) j.val>0 := fun j => Classical.choose_spec (jump_exists A j)
  have inj : Function.Injective f := by
    intro i j eq
    have z := good i
    rw [eq] at z
    rcases lt_trichotomy i j with l|l|l
    · exact False.elim (earlier_jump _ _ _ l z (good j))
    · exact l
    · exact False.elim (earlier_jump _ _ _ l (good j) z)
  Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card _).mpr ⟨inj,rfl⟩)

theorem ordered_jump (A : Square n) (j : Fin n) :
    0<growth (A.row (bySite A j)) j.val := Classical.choose_spec (jump_exists A j)

structure Ordered (n : ℕ) where
  row : ℕ → Path n
  cross : ∀ j < n, ∀ k < n, ∀ a b : Bool, (j≠k ∨ a≠b) →
    (∑ i ∈ range n, detC (column (row i) j a) (column (row i) k b))=1
  jump : ∀ i < n, 0<growth (row i) i

noncomputable def order (A : Square n) (hn : 0<n) : Ordered n where
  row := fun j => A.row (bySite A (if h : j<n then ⟨j,h⟩ else ⟨0,hn⟩))
  cross := by
    intro j hj k hk a b ab
    rw [← Fin.sum_univ_eq_sum_range,← A.cross _ hj _ hk _ _ ab]
    apply Fintype.sum_equiv (bySite A)
    intro i
    simp [i.isLt]
  jump := by
    intro i hi
    simpa [hi] using ordered_jump A ⟨i,hi⟩

def total (A : Square n) := ∑ i, ∑ j ∈ range n, bill (A.row i) j
def totalO (A : Ordered n) := ∑ i ∈ range n, ∑ j ∈ range n, bill (A.row i) j
theorem order_cost (A : Square n) (hn : 0<n) : totalO (order A hn)=total A := by
  unfold totalO total
  rw [← Fin.sum_univ_eq_sum_range]
  apply Fintype.sum_equiv (bySite A)
  intro i
  simp [order,i.isLt]

theorem under (A : Ordered n) {i t : ℕ} (hi : i<n) (ht : t ≤ i) :
    born ((A.row i).s t)=0 := by
  have h := rank_rise (A.row i) _ _ ht hi.le
  rw [(rank_edges _ (A.jump i hi)).1] at h
  exact Nat.eq_zero_of_le_zero h

theorem over (A : Ordered n) {i t : ℕ} (hi : i<t) (ht : t≤n) :
    born ((A.row i).s t)=1 := by
  have h := rank_rise (A.row i) (i+1) t hi ht
  rw [(rank_edges _ (A.jump i (lt_of_lt_of_le hi ht))).2] at h
  exact le_antisymm (born_limit _) h

#print axioms rank_rise
#print axioms jump_exists
#print axioms rank_edges
#print axioms earlier_jump
#print axioms ordered_jump
#print axioms order_cost
#print axioms under
#print axioms over
end Access


namespace Access
open Finset
variable {n t : ℕ}

theorem restrict_sum (w : ℕ → Bit) (ht : t≤n)
    (silent : ∀ i, t ≤ i → i<n → w i=0) :
    (∑ i : Fin t, w i.val) = ∑ i ∈ range n, w i := by
  rw [Fin.sum_univ_eq_sum_range,← sum_range_add_sum_Ico w ht]
  have e : ∑ i ∈ Ico t n, w i=0 :=
    sum_eq_zero fun i hi => silent i (mem_Ico.mp hi).1 (mem_Ico.mp hi).2
  rw [e,add_zero]

def oldColumns (A : Ordered n) (t : ℕ) (a : Site t) : Block t :=
  fun i => column (A.row i.val) a.1.val a.2
def nextColumn (A : Ordered n) (t : ℕ) (x : Bool) : Block t :=
  fun i => column (A.row i.val) t x

theorem old_frame (A : Ordered n) (ht : t≤n) (a b : Site t) (diff : a≠b) :
    form (oldColumns A t a) (oldColumns A t b)=1 := by
  unfold form oldColumns
  rw [restrict_sum (fun i => detC (column (A.row i) a.1.val a.2) (column (A.row i) b.1.val b.2)) ht]
  · refine A.cross _ (lt_of_lt_of_le a.1.isLt ht) _ (lt_of_lt_of_le b.1.isLt ht) _ _ ?_
    by_contra! eq
    exact diff (Prod.ext (Fin.ext eq.1) eq.2)
  intro i hi lt
  exact silent_past _ t ht (under A lt hi) _ _ a.1.isLt b.1.isLt _ _

theorem old_mid (A : Ordered n) (ht : t≤n) (i : Fin t) :
    (∑ a, oldColumns A t a i)=midpoint (A.row i.val) t := by
  rw [Fintype.sum_prod_type,center_sum _ t ht]
  simp_rw [Fintype.sum_bool]
  exact Fin.sum_univ_eq_sum_range (fun j => firstAxis (A.row i.val) j+
      secondAxis (A.row i.val) j) t

theorem old_response (A : Ordered n) (ht : t<n) (x : Bool) (a : Site t) :
    responses (oldColumns A t) (nextColumn A t x) a +
      detC (column (A.row t) t x) (column (A.row t) a.1.val a.2)=1 := by
  let w := fun i => detC (column (A.row i) t x) (column (A.row i) a.1.val a.2)
  have h : ∀ i, t+1 ≤ i → i<n → w i=0 := by
    intro i hi lt
    exact silent_past _ (t+1) ht (under A lt hi) _ _ (by omega)
      (Nat.lt_succ_of_lt a.1.isLt) _ _
  have z := restrict_sum w (show t+1≤n from ht) h
  rw [Fin.sum_univ_eq_sum_range,sum_range_succ] at z
  have o := A.cross t ht a.1.val (a.1.isLt.trans ht) x a.2 (Or.inl a.1.isLt.ne')
  change (∑ i : Fin t, w i.val)+w t=1
  rw [Fin.sum_univ_eq_sum_range,z]
  exact o

theorem silent_column (A : Ordered n) (ht : t<n) (x : Bool)
    (h : column (A.row t) t x=0) (i : Fin t) :
    column (A.row i.val) t x=midpoint (A.row i.val) t := by
  have cl := old_frame A ht.le
  have same : nextColumn A t x=(fun j => ∑ a, oldColumns A t a j) := by
    apply uniqueness _ cl
    rw [sum_response _ cl]
    funext a
    have hit := old_response A ht x a
    rw [h,show ∀ z, detC 0 z=0 by intro z; simp [detC],add_zero] at hit
    exact hit
  rw [← old_mid A ht.le i]
  exact congrFun same i

theorem doubles (A : Ordered n) (ht : t<n) (reg : regular (A.row t) t)
    {i : ℕ} (hi : i<t) : firstAxis (A.row i) t=secondAxis (A.row i) t := by
  have cl := old_frame A ht.le
  have same : nextColumn A t true=nextColumn A t false := by
    apply uniqueness _ cl
    funext a
    have x := old_response A ht true a
    have y := old_response A ht false a
    have e := (even_past (A.row t) t ht (under A ht le_rfl)
        (over A (Nat.lt_succ_self _) ht) reg _ a.1.isLt a.2).2
    change detC (column (A.row t) t true) _=detC (column (A.row t) t false) _ at e
    rw [e] at x
    exact add_right_cancel (x.trans y.symm)
  exact congrFun same ⟨i,hi⟩

#print axioms restrict_sum
#print axioms old_frame
#print axioms old_mid
#print axioms old_response
#print axioms silent_column
#print axioms doubles
end Access


namespace Access
open Finset
variable {n t i j k : ℕ}
def smooth (A : Ordered n) (a b : ℕ) : Prop :=
  ∀ t : ℕ, a≤t → t<b → regular (A.row t) t

theorem flat (A : Ordered n) (ht : t<n) (reg : regular (A.row t) t) (hi : i<t) :
    midpoint (A.row i) (t+1)=midpoint (A.row i) t := by
  rw [(path_step _ _ ht).1,doubles A ht reg hi,add_assoc,twiceC,add_zero]

theorem flat_run (A : Ordered n) {a b : ℕ} (hb : b≤n) (hi : i<a)
    (le : a≤b) (run : smooth A a b) :
    midpoint (A.row i) b=midpoint (A.row i) a := by
  induction b with
  | zero => omega
  | succ b ih =>
    rcases (Nat.le_succ_iff.mp le) with eq|eq
    · rw [flat A hb (run b eq (Nat.lt_succ_self _)) (hi.trans_le eq)]
      exact ih (by omega) eq (fun t u v => run t u (by omega))
    · rw [eq]

theorem flat_ink (A : Ordered n) (ht : t<n) (reg : regular (A.row t) t)
    (hi : i<t) (b : Bool) :
    thin (column (A.row i) t b) (midpoint (A.row i) t) := by
  have e := doubles A ht reg hi
  have x := (local_law _ _ _ ((A.row i).live _ ht)).2.2.2.2.2.2.1 (over A hi ht.le) e
  change thin (firstAxis (A.row i) t) _ at x
  cases b
  · change thin (secondAxis (A.row i) t) _
    rwa [← e]
  · exact x

theorem odd_hits (A : Ordered n) (ht : t<n) (odd : ¬regular (A.row t) t) (hi : i<t) :
    spot (A.row i) t=2 := by
  have e : ∃ b, column (A.row t) t b=0 := by
    unfold regular at odd
    by_cases h : (A.row t).x t=0
    · exact ⟨true,by simp [column,firstAxis,h]; decide⟩
    · have z : (A.row t).y t=0 := not_ne_iff.mp (fun a => odd ⟨h,a⟩)
      exact ⟨false,by simp [column,secondAxis,z]; decide⟩
  obtain ⟨b,hb⟩ := e
  have eq := silent_column A ht b hb ⟨i,hi⟩
  have old := over A hi ht.le
  rcases full_touch _ _ _ ((A.row i).live _ ht) old with no | pay
  · exfalso
    apply before_nonzero _ old
    change midpoint (A.row i) t=0
    rw [← eq]
    cases b
    · exact no.2
    · exact no.1
  · exact pay

theorem flat_old (A : Ordered n) (hk : k≤n) (hj : j<k) (hi : i<k)
    (neq : i≠j) (run : smooth A j k) (b : Bool) :
    thin (column (A.row i) j b) (midpoint (A.row i) k) := by
  rcases neq.lt_or_gt with lt|gt
  · rw [flat_run A hk lt hj.le run]
    exact flat_ink A (hj.trans_le hk) (run _ le_rfl hj) lt _
  · have ii : i<n := hi.trans_le hk
    rw [flat_run A hk (Nat.lt_succ_self i) hi (fun t a v => run t (by omega) v)]
    exact (even_past _ i ii (under A ii le_rfl)
      (over A (Nat.lt_succ_self i) ii) (run i gt.le hi) _ gt b).1

theorem no_touch (p : Path n) (t : ℕ) (ht : t<n) (old : born (p.s t)=1)
    (h : spot p t≠2) (a : Bool) : column p t a=0 := by
  rcases full_touch _ _ _ (p.live t ht) old with x|x
  · cases a
    · exact x.2
    · exact x.1
  · exact False.elim (h x)

theorem skipped_letter (A : Ordered n) (hk : k<n) (hj : j<k)
    (run : smooth A j (k+1)) (skip : spot (A.row j) k≠2)
    (c : Bool) : column (A.row k) j c≠0 := by
  by_contra silence
  have cross := A.cross j (hj.trans hk) k hk c true (Or.inl hj.ne)
  have z : (∑ i ∈ range n, detC (column (A.row i) j c) (column (A.row i) k true))=0 := by
    refine sum_eq_zero fun i hi => ?_
    have hn : i<n := mem_range.mp hi
    rcases lt_trichotomy i k with lt|eq|gt
    · by_cases eq : i=j
      · subst i
        rw [no_touch _ _ hk (over A hj hk.le) skip]
        simp [detC]
      have p := flat_old A hk.le hj lt eq (fun t a b => run t a (by omega)) c
      have q := flat_ink A hk (run _ hj.le (Nat.lt_succ_self _)) lt true
      exact thin_zero p q
    · subst i
      simp [silence,detC]
    · exact silent_past _ (k+1) hk (under A hn gt) _ _ (by omega) (by omega) _ _
  exact zero_ne_one (z.symm.trans cross)

theorem pay_pair (A : Ordered n) (hk : k<n) (hj : j<k)
    (run : smooth A j (k+1)) : 2≤spot (A.row j) k+spot (A.row k) j := by
  by_cases h : spot (A.row j) k=2
  · omega
  have a : (A.row k).x j≠0 := by
    intro eq
    apply skipped_letter A hk hj run h true
    simp [column,firstAxis,eq]; decide
  have b : (A.row k).y j≠0 := by
    intro eq
    apply skipped_letter A hk hj run h false
    simp [column,secondAxis,eq]; decide
  simp [spot,mass,a,b]

#print axioms flat
#print axioms flat_run
#print axioms flat_ink
#print axioms odd_hits
#print axioms flat_old
#print axioms no_touch
#print axioms skipped_letter
#print axioms pay_pair
end Access


namespace Access
open Finset
variable {n t k j : ℕ}
def area (A : Ordered n) (m : ℕ) : ℕ :=
  ∑ i ∈ range m, ∑ j ∈ range m, spot (A.row i) j
def accrued (A : Ordered n) (m : ℕ) := area A m-2*m

theorem area_step (A : Ordered n) (m : ℕ) :
    area A (m+1)=area A m +
      (∑ i ∈ range m, spot (A.row i) m) + ∑ j ∈ range (m+1), spot (A.row m) j := by
  unfold area
  rw [sum_range_succ]
  congr 1
  simp_rw [sum_range_succ, sum_add_distrib]

theorem complete_width (s : State) (h : born s=1) : width s=2 := by
  revert h
  fin_cases s <;> decide

theorem two_slots (A : Ordered n) (ht : t<n) :
    2≤∑ j ∈ range (t+1), spot (A.row t) j := by
  rw [path_cost _ _ ht,complete_width _ (over A (Nat.lt_succ_self t) ht)]
  omega

theorem area_min (A : Ordered n) (ht : t≤n) : 2*t≤area A t := by
  induction t with
  | zero => simp [area]
  | succ t ih =>
    rw [area_step]
    have h := two_slots A ht
    have := ih (by omega)
    omega

theorem odd_cost (A : Ordered n) (ht : t<n) (bad : ¬regular (A.row t) t) :
    accrued A t+2*t ≤ accrued A (t+1) := by
  have h : (∑ i ∈ range t, spot (A.row i) t)=2*t := by
    rw [sum_congr rfl (fun i hi => odd_hits A ht bad (mem_range.mp hi))]
    simp [Nat.mul_comm]
  unfold accrued
  rw [area_step,h]
  have := two_slots A ht
  have := area_min A ht.le
  omega

theorem even_cost (A : Ordered n) (ht : t<n) (hj : j≤t)
    (run : smooth A j (t+1)) : accrued A t+2*(t-j) ≤ accrued A (t+1) := by
  have h : 2*(t-j) ≤ (∑ i ∈ range t, spot (A.row i) t)+(∑ i ∈ range t, spot (A.row t) i) := by
    rw [← sum_add_distrib]
    calc
      _ = ∑ _ ∈ Ico j t, (2:ℕ) := by simp [Nat.mul_comm]
      _ ≤ ∑ i ∈ Ico j t, (spot (A.row i) t+spot (A.row t) i) := by
        refine sum_le_sum fun i hi => ?_
        obtain ⟨l,r⟩ := mem_Ico.mp hi
        exact pay_pair A ht r (fun k a b => run k (l.trans a) b)
      _ ≤ _ := sum_le_sum_of_subset (fun i hi => mem_range.mpr (mem_Ico.mp hi).2)
  have z : spot (A.row t) t=2 := by
    obtain ⟨a,b⟩ := run t hj (Nat.lt_succ_self _)
    simp [spot,mass,a,b]
  unfold accrued
  rw [area_step,sum_range_succ,z]
  have := area_min A ht.le
  omega

theorem batch_cost (A : Ordered n) (a b : ℕ) (ht : a+b≤n) (run : smooth A a (a+b)) :
    accrued A a+b*b ≤ accrued A (a+b)+b := by
  induction b with
  | zero => simp
  | succ b ih =>
    have h := even_cost A (t:=a+b) ht (Nat.le_add_right a b) run
    rw [Nat.add_sub_cancel_left] at h
    have h1 := ih (by omega) (fun k u v => run k u (by omega))
    rw [← add_assoc a b 1]
    nlinarith

theorem complete_bill (A : Ordered n) : accrued A n=2*totalO A := by
  unfold accrued area totalO
  simp_rw [exact_cost,sum_add_distrib,← mul_sum]
  simp [Nat.mul_comm]

#print axioms area_step
#print axioms complete_width
#print axioms two_slots
#print axioms area_min
#print axioms odd_cost
#print axioms even_cost
#print axioms batch_cost
#print axioms complete_bill
end Access


namespace Access
open Finset
variable {n : ℕ}

/- No input about predicted birth sites is needed. Both the ordering and
the amortization follow from Square's assumptions. -/
theorem to_batches (A : Ordered n) (m : ℕ) (hm : m≤n) : BatchFloor m (accrued A m) := by
  induction m using Nat.strong_induction_on with
  | ind m ih =>
    let S := (range m).filter (fun i => ¬regular (A.row i) i)
    by_cases some : S.Nonempty
    · let t := S.max' some
      have mt : t∈S := max'_mem S some
      have lt : t<m := mem_range.mp (mem_filter.mp mt).1
      have odd := odd_cost A (lt.trans_le hm) (mem_filter.mp mt).2
      let b := m-(t+1)
      have eq : t+1+b=m := Nat.add_sub_of_le lt
      have run : smooth A (t+1) (t+1+b) := by
        intro i hi lo
        by_contra h
        have mem : i∈S := mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩
        exact Nat.not_lt_of_ge (show i≤t from le_max' S i mem) hi
      have tail := batch_cost A (t+1) b (by omega) run
      rw [eq] at tail
      have split := BatchFloor.split (ih t lt (lt.le.trans hm)) b (accrued A m) (by omega)
      rwa [eq] at split
    · have run : smooth A 0 (0+m) := by
        intro i _ hi
        by_contra h
        exact some ⟨i,mem_filter.mpr ⟨mem_range.mpr (by omega),h⟩⟩
      have tail := batch_cost A 0 m (by omega) run
      rw [zero_add] at tail
      exact .first _ _ (by omega)

theorem full_batches (A : Square n) (hn : 0<n) : BatchFloor n (2*total A) := by
  have h := to_batches (order A hn) n le_rfl
  rwa [complete_bill,order_cost] at h

theorem discrete_price (A : Square n) (hn : 0<n) (L : ℕ) :
    6*L*n ≤ 6*total A+L*(L+1)*(L+5) := by
  have h := integer_floor (full_batches A hn) L
  unfold discount at h
  omega

theorem full_price (A : Square n) (hn : 0<n) :
    (2:ℝ)/3*n*Real.sqrt (2*n) ≤ total A+6*n := by
  have h := leading_floor (full_batches A hn) hn
  push_cast at h
  linarith

theorem weighted_price (A : Square n) (hn : 0<n) (w : Fin n → ℕ → ℝ)
    (paid : ∀ i j, j<n → (bill (A.row i) j:ℝ)≤w i j) :
    (2:ℝ)/3*n*Real.sqrt (2*n) ≤ (∑ i, ∑ j ∈ range n, w i j)+6*n := by
  apply (full_price A hn).trans
  apply add_le_add_left
  unfold total
  push_cast
  exact sum_le_sum fun i _ => sum_le_sum fun j hj => paid i j (mem_range.mp hj)

#print axioms to_batches
#print axioms full_batches
#print axioms discrete_price
#print axioms full_price
#print axioms weighted_price
end Access


namespace Access
open Finset

/- Each paid local table entry has exactly two three-letter witnesses.
The transmitted amplitude for a witness at strength b is at most √b. -/
def hit (a b : ℕ) := if a+b=3 then 1 else 0
def ax1 (s : State) (x y : Ink) := hit (count s x y 1) (count s x y 3)
def ax2 (s : State) (x y : Ink) := hit (count s x y 2) (count s x y 3)
def ax3 (s : State) (x y : Ink) := hit (count s x y 1) (count s x y 2)

theorem twice_paid (s : State) (x y : Ink) :
    allowed s x y=true → ax1 s x y+ax2 s x y+ax3 s x y=2*unitBill s x y := by
  fin_cases s <;> fin_cases x <;> fin_cases y <;> decide +kernel

variable {n : ℕ}
noncomputable def productCap (a : Path n) (b : ℕ → ℝ) (f : State → Ink → Ink → ℕ) :=
  ∏ j ∈ range n, Real.sqrt (b j) ^ f (a.s j) (a.x j) (a.y j)
noncomputable def jointCap (a : Path n) (b : ℕ → ℝ) :=
  ∏ j ∈ range n, (b j)^bill a j

theorem cap_id (a : Path n) (b : ℕ → ℝ) (nn : ∀ j<n, 0≤b j) :
    productCap a b ax1*productCap a b ax2*productCap a b ax3=jointCap a b := by
  unfold productCap jointCap
  rw [← prod_mul_distrib,← prod_mul_distrib]
  refine prod_congr rfl fun j hj => ?_
  have lt := mem_range.mp hj
  rw [← pow_add,← pow_add,twice_paid _ _ _ (a.live _ lt),pow_mul,
      Real.sq_sqrt (nn _ lt)]
  rfl

theorem bell_product {f x y z : ℝ} (p : 0≤f)
    (a : f≤x) (b : f≤y) (c : f≤z) (sum : x+y+z=1+2*f) :
    f^2≤x*y*z := by
  have e : f*x+f*y-f^2 ≤ x*y := by nlinarith
  have g : f^2*x+f^2*y+f^2*z-2*f^3 ≤ (f*x+f*y-f^2)*z := by
    nlinarith [mul_nonneg p (mul_nonneg (sub_nonneg.mpr a) (sub_nonneg.mpr c)),
      mul_nonneg p (mul_nonneg (sub_nonneg.mpr b) (sub_nonneg.mpr c))]
  nlinarith [mul_le_mul_of_nonneg_right e (p.trans c),
    congrArg (fun k => f^2*k) sum]

theorem joint_strength (a : Path n) (b : ℕ → ℝ) (nn : ∀ j<n, 0≤b j)
    {f x y z : ℝ} (p : 0≤f) (lx : f≤x) (ly : f≤y) (lz : f≤z) (sum : x+y+z=1+2*f)
    (hx : x≤productCap a b ax1) (hy : y≤productCap a b ax2) (hz : z≤productCap a b ax3) :
    f^2≤jointCap a b := by
  rw [← cap_id a b nn]
  exact (bell_product p lx ly lz sum).trans
    (mul_le_mul (mul_le_mul hx hy (p.trans ly) ((p.trans lx).trans hx)) hz (p.trans lz)
      (mul_nonneg ((p.trans lx).trans hx) ((p.trans ly).trans hy)))

theorem touch_bound (a : Path n) (b : ℕ → ℝ) (nn : ∀ j<n, 0≤b j)
    (hi : ∀ j<n, b j≤1) (t : ℕ) (ht : t<n) (pay : bill a t=1) :
    jointCap a b≤b t := by
  let g := fun j => (b j)^bill a j
  change (∏ j ∈ range n, g j)≤b t
  rw [← mul_prod_erase _ g (mem_range.mpr ht)]
  have bound : (∏ j ∈ (range n).erase t, g j) ≤ 1 := by
    have aux : ∀ s : Finset ℕ, s ⊆ range n → (∏ j ∈ s, g j)≤1 := by
      intro s hs
      induction s using Finset.induction_on with
      | empty => simp
      | @insert c s hc ih =>
        have lt : c<n := mem_range.mp (hs (mem_insert_self _ _))
        have v := nn c lt
        rw [prod_insert hc]
        exact (mul_le_of_le_one_right (pow_nonneg v _) (ih (fun a ha =>
          hs (mem_insert_of_mem ha)))).trans (pow_le_one₀ v (hi c lt))
    exact aux _ (erase_subset _ _)
  rw [show g t=b t by simp [g,pay]]
  exact mul_le_of_le_one_right (nn t ht) bound

theorem no_first (a : Path n) : bill a 0=0 := by
  unfold bill
  rw [a.start]
  generalize a.x 0=x
  generalize a.y 0=y
  fin_cases x <;> fin_cases y <;> decide

#print axioms twice_paid
#print axioms cap_id
#print axioms bell_product
#print axioms joint_strength
#print axioms touch_bound
#print axioms no_first
end Access


namespace Access
open Finset
variable {n : ℕ}
theorem binary_bill (a : Path n) (j : ℕ) : bill a j=0 ∨ bill a j=1 := by
  unfold bill unitBill
  split <;> simp

theorem cap_log (a : Path n) (b : ℕ → ℝ) (nn : ∀ j<n, 0≤b j)
    (hi : ∀ j<n, b j≤1) {f : ℝ} (pos : 0<f) (good : f^2≤jointCap a b) :
    (∑ j ∈ range n, (bill a j:ℝ))+2*Real.log f ≤ ∑ j ∈ range n, b j := by
  have low : ∀ j ∈ range n, 0<(b j)^bill a j := by
    intro j hj
    rcases binary_bill a j with z|p
    · simp [z]
    · have h := touch_bound a b nn hi j (mem_range.mp hj) p
      rw [p,pow_one]
      exact lt_of_lt_of_le (by positivity : 0<f^2) (good.trans h)
  have hlog := Real.log_le_log (by positivity : 0<f^2) good
  unfold jointCap at hlog
  rw [Real.log_pow,Real.log_prod (fun i hi => (low i hi).ne')] at hlog
  push_cast at hlog
  have term : ∀ j ∈ range n, (bill a j:ℝ)+Real.log ((b j)^bill a j)≤b j := by
    intro j hj
    rcases binary_bill a j with z|p
    · simpa [z] using nn j (mem_range.mp hj)
    · have z := low _ hj
      rw [p,pow_one] at z
      rw [p,pow_one,Nat.cast_one]
      linarith [Real.log_le_sub_one_of_pos z]
  have h := sum_le_sum term
  rw [sum_add_distrib] at h
  linarith

theorem cap_linear (a : Path n) (b : ℕ → ℝ) (nn : ∀ j<n, 0≤b j)
    (hi : ∀ j<n, b j≤1) {f : ℝ} (upper : f≤1) (good : f^2≤jointCap a b) :
    (∑ j ∈ range n, (bill a j:ℝ)) ≤
      (∑ j ∈ range n, b j)+2*n*(1-f) := by
  have h : ∀ j ∈ range n, (bill a j:ℝ) ≤ b j+2*(1-f) := by
    intro j hj
    have lt := mem_range.mp hj
    rcases binary_bill a j with z|p
    · rw [z,Nat.cast_zero]
      linarith [nn j lt]
    · have e := good.trans (touch_bound a b nn hi _ lt p)
      rw [p,Nat.cast_one]
      nlinarith [sq_nonneg (1-f)]
  have q := sum_le_sum h
  rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at q
  linarith

theorem robust_total (A : Square n) (hn : 0<n) (b : Fin n → ℕ → ℝ) (f : Fin n → ℝ)
    (nn : ∀ i j, j<n → 0≤b i j) (hi : ∀ i j, j<n → b i j≤1) (upper : ∀ i, f i≤1)
    (good : ∀ i, (f i)^2≤jointCap (A.row i) (b i)) :
    (2:ℝ)/3*n*Real.sqrt (2*n) ≤ (∑ i, ∑ j ∈ range n, b i j)+6*n+
      2*n*(∑ i, (1-f i)) := by
  have h := sum_le_sum (s:=univ) fun i _ => cap_linear (A.row i) (b i) (nn i) (hi i)
    (upper i) (good i)
  rw [sum_add_distrib,← mul_sum] at h
  have e := full_price A hn
  unfold total at e
  push_cast at e
  linarith

theorem robust_uniform (A : Square n) (hn : 0<n) (b : Fin n → ℕ → ℝ)
    (nn : ∀ i j, j<n → 0≤b i j) (hi : ∀ i j, j<n → b i j≤1)
    {f : ℝ} (pos : 0<f) (good : ∀ i, f^2 ≤ jointCap (A.row i) (b i)) :
    (2:ℝ)/3*n*Real.sqrt (2*n) ≤ (∑ i, ∑ j ∈ range n, b i j)+n*(6-2*Real.log f) := by
  have h := sum_le_sum (s:=univ) fun i _ => cap_log (A.row i) (b i) (nn i) (hi i)
    pos (good i)
  rw [sum_add_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at h
  have e := full_price A hn
  unfold total at e
  push_cast at e
  linarith

theorem all_positive (f : Fin n → ℝ) (upper : ∀ i, f i≤1)
    (e : (∑ i, (1-f i))<1) : ∀ i, 0<f i := by
  intro i
  have h : 1-f i ≤ ∑ j, (1-f j) :=
    single_le_sum (f := fun j => 1-f j) (fun j _ => sub_nonneg.mpr (upper j)) (mem_univ i)
  linarith

#print axioms binary_bill
#print axioms cap_log
#print axioms cap_linear
#print axioms robust_total
#print axioms robust_uniform
#print axioms all_positive
end Access


namespace Access

/- c is the part of the strength available to rows with one mandatory cell
or with no small axis. The other contributing rows can earn at most half
their strength. d counts targets without a small axis. -/
theorem spare_absorb {s c k z x : ℝ} (cs : c≤s)
    (cap : s≤1) (kl : 1≤k) (p : 0≤z) (sz : s=z^2) (cx : c=x^2) :
    k*x+(s-c)/2≤k*z := by
  have xz : x≤z := by nlinarith
  have top : z≤1 := by nlinarith
  nlinarith [mul_nonneg (sub_nonneg.mpr xz) (sub_nonneg.mpr kl),
    mul_nonneg (sub_nonneg.mpr xz) (show 0≤2-z-x by linarith)]

theorem sparse_profile {d t : ℝ} (dn : 0≤d) (types : t≤3 ∨ t≤2*d+2) :
    t+5*d/4≤(2+d/2)^2 ∧ t+5*d/4≤3+13*d/4 := by
  rcases types with h|h
  · constructor
    · nlinarith [sq_nonneg d]
    · linarith
  · constructor
    · nlinarith [sq_nonneg (d-5/2)]
    · linarith

theorem small_optimum {d t s c f : ℝ} (dn : 0≤d) (types : t≤3 ∨ t≤2*d+2)
    (cn : 0≤c) (cs : c≤s) (cap : s≤1)
    (gain : f≤Real.sqrt ((t+5*d/4)*c)-d/2+(s-c)/2) :
    f≤1+Real.sqrt s := by
  have p := sparse_profile dn types
  have h : Real.sqrt ((t+5*d/4)*c)≤(2+d/2)*Real.sqrt c := by
    apply Real.sqrt_le_iff.mpr
    constructor
    · positivity
    · rw [mul_pow,Real.sq_sqrt cn]
      exact mul_le_mul_of_nonneg_right p.1 cn
  have z := spare_absorb cs cap (by linarith : 1≤2+d/2)
    (Real.sqrt_nonneg s) (Real.sq_sqrt (cn.trans cs)).symm
    (Real.sq_sqrt cn).symm
  have lt : Real.sqrt s≤1 := (Real.sqrt_le_iff.mpr ⟨by norm_num,by linarith⟩)
  nlinarith [mul_nonneg dn (sub_nonneg.mpr lt)]

theorem one_free {s c f : ℝ} (cn : 0≤c) (cs : c≤s) (cap : s≤1)
    (gain : f≤1+Real.sqrt c+(s-c)/2) : f≤1+Real.sqrt s := by
  have h := spare_absorb cs cap (by norm_num : (1:ℝ)≤1)
    (Real.sqrt_nonneg s) (Real.sq_sqrt (cn.trans cs)).symm
    (Real.sq_sqrt cn).symm
  linarith

theorem large_budget {d t s c f : ℝ} (dn : 0≤d) (types : t≤3 ∨ t≤2*d+2)
    (cn : 0≤c) (cs : c≤s)
    (gain : f≤Real.sqrt ((t+5*d/4)*c)-d/2+(s-c)/2) : f≤3/8+2*s := by
  have p := sparse_profile dn types
  have h : Real.sqrt ((t+5*d/4)*c) ≤ (3+13*d/4)/8+2*c := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity,?_⟩
    nlinarith [mul_le_mul_of_nonneg_right p.2 cn,sq_nonneg ((3+13*d/4)/8-2*c)]
  linarith

theorem three_costs {u v w s : ℝ} (j : u^2+v^2+w^2≤s) :
    u+v+w≤Real.sqrt (5*s) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (u-v),sq_nonneg (v-w),sq_nonneg (w-u)]

theorem repeated_cost {x y s : ℝ} (h : x^2+y^2≤s) :
    2*x+y≤Real.sqrt (5*s) := by
  apply Real.le_sqrt_of_sq_le
  nlinarith [sq_nonneg (x-2*y)]

theorem two_charges {p a b : ℝ} (x : p^2≤a*b) : 2*p≤a+b ∨ a+b<0 := by
  by_cases h : a+b<0
  · exact Or.inr h
  · left
    nlinarith [sq_nonneg (a-b)]

#print axioms spare_absorb
#print axioms sparse_profile
#print axioms small_optimum
#print axioms one_free
#print axioms large_budget
#print axioms three_costs
#print axioms repeated_cost
#print axioms two_charges
end Access


namespace Access
open Finset
variable {α : Type} [DecidableEq α]

theorem second_of_pair {p : Finset α} {x : α} (two : p.card=2) (in1 : x∈p) :
    ∃ y, y≠x ∧ p={x,y} := by
  obtain ⟨a,b,ne,hp⟩ := card_eq_two.mp two
  subst p
  simp only [mem_insert,mem_singleton] at in1
  rcases in1 with rfl|rfl
  · exact ⟨_,ne.symm,rfl⟩
  · exact ⟨_,ne,pair_comm _ _⟩

theorem star_size (F : Finset (Finset α)) (U : Finset α) (x : α)
    (valid : ∀ p∈F, p.card=2 ∧ p ⊆ U)
    (star : ∀ p∈F, x∈p) : F.card≤(U.erase x).card := by
  let f := fun y => ({x,y} : Finset α)
  have sub : F ⊆ (U.erase x).image f := by
    intro p hp
    obtain ⟨y,ne,eq⟩ := second_of_pair (valid _ hp).1 (star p hp)
    have yup : y ∈ U := (valid _ hp).2 (by simp [eq])
    exact mem_image.mpr ⟨y,mem_erase.mpr ⟨ne,yup⟩,eq.symm⟩
  exact (card_le_card sub).trans card_image_le

def meet (F : Finset (Finset α)) := ∀ p ∈ F, ∀ q ∈ F, ∃ a, a∈p ∧ a∈q

theorem hits_both {F : Finset (Finset α)} (common : meet F)
    {x y z : α} (p : {x,y}∈F) (q : {x,z}∈F) (ne : y≠z)
    (two : ∀ r∈F, r.card=2) (r : Finset α) (hr : r∈F) (missing : x∉r) :
    r={y,z} := by
  have hit : ∀ w : α, {x,w}∈F → w∈r := by
    intro w hw
    obtain ⟨l,hl,hl'⟩ := common _ hw _ hr
    simp only [mem_insert,mem_singleton] at hl
    rcases hl with rfl|rfl
    · exact False.elim (missing hl')
    · exact hl'
  have sub : ({y,z} : Finset α) ⊆ r := by
    intro w hw
    simp only [mem_insert,mem_singleton] at hw
    rcases hw with rfl|rfl
    · exact hit _ p
    · exact hit _ q
  exact (eq_of_subset_of_card_le sub (by rw [card_pair ne,two r hr])).symm

theorem meeting_size (F : Finset (Finset α)) (U : Finset α)
    (valid : ∀ p∈F, p.card=2 ∧ p ⊆ U) (common : meet F) :
    F.card≤3 ∨ F.card<U.card := by
  by_cases small : F.card≤3
  · exact Or.inl small
  have star : ∀ x, (∀ p∈F,x∈p) → F.card<U.card := by
    intro x hx
    obtain ⟨p,hp⟩ := card_pos.mp (show 0<F.card by omega)
    have k := star_size F U x valid hx
    have inU := (valid p hp).2 (hx p hp)
    rw [card_erase_of_mem inU] at k
    omega
  obtain ⟨p,hp,q,hq,neq⟩ := one_lt_card.mp (show 1<F.card by omega)
  obtain ⟨x,xp,xq⟩ := common p hp q hq
  obtain ⟨y,ny,eq⟩ := second_of_pair (valid p hp).1 xp
  obtain ⟨z,nz,eq'⟩ := second_of_pair (valid q hq).1 xq
  subst p; subst q
  have yz : y≠z := by intro e; exact neq (by rw [e])
  by_cases all : ∀ r∈F, x∈r
  · exact Or.inr (star _ all)
  push Not at all
  obtain ⟨r,hr,xr⟩ := all
  have two := fun r h => (valid r h).1
  have e := hits_both common hp hq yz two r hr xr
  subst r
  have sub : F⊆({{x,y},{x,z},{y,z}} : Finset (Finset α)) := by
    intro s hs
    simp only [mem_insert,mem_singleton]
    by_cases xs : x∈s
    · obtain ⟨v,nv,ev⟩ := second_of_pair (two s hs) xs
      subst s
      obtain ⟨w,h1,h2⟩ := common _ hs _ hr
      simp only [mem_insert,mem_singleton] at h1 h2
      rcases h1 with rfl|rfl
      · exact False.elim (h2.elim ny.symm nz.symm)
      · rcases h2 with rfl|rfl <;> simp
    · exact Or.inr (Or.inr (hits_both common hp hq yz two s hs xs))
  exact Or.inl ((card_le_card sub).trans card_le_three)

#print axioms second_of_pair
#print axioms star_size
#print axioms hits_both
#print axioms meeting_size
end Access


namespace Access
open Finset
/- Tally the possible linear row separately from the families of cubic cores. -/
theorem no_linear {α : Type} [DecidableEq α] (F : Finset (Finset α)) (U : Finset α)
    (d : ℕ) (size : U.card=2*d)
    (shape : F.card≤3 ∨ ((∀ p∈F, p.card=2 ∧ p ⊆ U) ∧ meet F)) :
    F.card≤3 ∨ F.card≤2*d+2 := by
  rcases shape with h|⟨valid,common⟩
  · exact Or.inl h
  have := meeting_size F U valid common
  omega

theorem with_linear {α : Type} [DecidableEq α] (F : Finset (Finset α)) (U : Finset α)
    (d : ℕ) (size : U.card=2*d+2) (x : α) (hx : x∈U)
    (valid : ∀ p∈F, p.card=2 ∧ p ⊆ U) (star : ∀ p∈F, x∈p) :
    F.card+1≤2*d+2 := by
  have h := star_size F U x valid star
  rw [card_erase_of_mem hx] at h
  omega

variable {ι : Type} [Fintype ι]
theorem earnings (v c w p s : ι → ℝ)
    (cn : ∀ i, 0≤c i) (wc : ∀ i, 0≤w i)
    (per : ∀ i, v i ≤ Real.sqrt (w i)*Real.sqrt (c i)-p i+(s i-c i)/2) :
    (∑ i,v i) ≤ Real.sqrt ((∑ i,w i)*(∑ i,c i))-(∑ i,p i)+((∑ i,s i)-(∑ i,c i))/2 := by
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun i => Real.sqrt (w i)) (fun i => Real.sqrt (c i))
  simp_rw [Real.sq_sqrt (wc _),Real.sq_sqrt (cn _)] at cs
  have bound := Real.le_sqrt_of_sq_le cs
  have h := sum_le_sum (s:=univ) (fun i _ => per i)
  rw [sum_add_distrib,sum_sub_distrib,← sum_div,sum_sub_distrib] at h
  linarith

theorem small_total (v c w p s : ι → ℝ)
    (cn : ∀ i, 0≤c i) (le : ∀ i, c i≤s i) (wc : ∀ i, 0≤w i)
    (per : ∀ i, v i ≤ Real.sqrt (w i)*Real.sqrt (c i)-p i+(s i-c i)/2)
    {d t : ℝ} (dn : 0≤d) (types : t≤3 ∨ t≤2*d+2)
    (wt : ∑ i, w i=t+5*d/4) (pen : ∑ i,p i=d/2) (cap : ∑ i,s i≤1) :
    ∑ i,v i ≤ 1+Real.sqrt (∑ i,s i) := by
  have h := earnings v c w p s cn wc per
  rw [wt,pen] at h
  exact small_optimum dn types (sum_nonneg fun i _ => cn i)
    (sum_le_sum fun i _ => le i) cap h

theorem bad_direction (v s : ℝ) (h : 2*v+1 ≤ Real.sqrt (5*s)) :
    v ≤ Real.sqrt (5/4)*Real.sqrt s-1/2 := by
  rw [← Real.sqrt_mul (by norm_num : (0:ℝ)≤5/4),
    show 5/4*s=5*s/2^2 by ring,Real.sqrt_div' _ (by norm_num)]
  rw [Real.sqrt_sq (by norm_num : (0:ℝ)≤2)]
  linarith

theorem count_free {b p s : ℝ} (m : 1<s) (z : 0≤p) (h : b≤1+Real.sqrt p+(s-p)/2) :
    b ≤ 3*s := by
  nlinarith [sq_nonneg (Real.sqrt p-1),Real.sq_sqrt z]

#print axioms no_linear
#print axioms with_linear
#print axioms earnings
#print axioms small_total
#print axioms bad_direction
#print axioms count_free
end Access


/- A binary symplectic space of dimension 2r has at most 2r+1 mutually
anticommuting labels. Add one parity bit to make the synthesis injective. -/
namespace Access
open Finset
variable {ι : Type} [Fintype ι] {r q : ℕ}

def encodeBits (T : ι → Block r) (w : ι → Bit) : Block r × Bit :=
  (fun k => ∑ i, (w i*(T i k).1,w i*(T i k).2),∑ i,w i)

theorem parity_read (T : ι → Block r) (cl : ∀ i j, i≠j → form (T i) (T j)=1)
    (w : ι → Bit) (j : ι) :
    form (encodeBits T w).1 (T j)+(encodeBits T w).2=w j := by
  classical
  unfold form encodeBits
  simp only [det_sum,scalar_form]
  rw [sum_comm]
  simp_rw [← mul_sum]
  have ev : ∀ i, w i*(∑ k,detC (T i k) (T j k))=w i+(if i=j then w i else 0) := by
    intro i
    by_cases h : i=j
    · subst i
      simp [same_det,twice]
    · change w i*form (T i) (T j)=_
      rw [ite_eq_right h,cl i j h,mul_one,add_zero]
  simp_rw [ev]
  rw [sum_add_distrib,sum_ite_eq',ite_eq_left (mem_univ _)]
  rw [add_comm _ (w j),add_assoc,twice,add_zero]

theorem anti_limit (T : ι → Block r) (cl : ∀ i j, i≠j → form (T i) (T j)=1) :
    Fintype.card ι≤2*r+1 := by
  classical
  have inj : Function.Injective (encodeBits T) := by
    intro a b h
    funext j
    have z := parity_read T cl a j
    rw [h,parity_read T cl] at z
    exact z.symm
  have count := Fintype.card_le_of_injective (encodeBits T) inj
  simp only [Fintype.card_fun,Fintype.card_prod,Block,Color,Bit,
    Fintype.card_fin,ZMod.card] at count
  rw [← sq,← pow_mul,← pow_succ] at count
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℕ)<2)).mp count

omit [Fintype ι]
structure Projection (ι : Type) (q r : ℕ) where
  main : ι → Block q
  rest : ι → Block r
  clique : ∀ i j, i≠j → form (main i) (main j)+form (rest i) (rest j)=1

theorem omitted (p : Projection ι q r) (s : Finset ι)
    (agree : ∀ i∈s, ∀ j∈s, i≠j → form (p.main i) (p.main j)=0) :
    s.card≤2*r+1 := by
  let T := fun i : s => p.rest i.val
  have c : ∀ i j, i≠j → form (T i) (T j)=1 := by
    intro i j ne
    have diff : i.val≠j.val := fun eq => ne (Subtype.ext eq)
    have h := p.clique _ _ diff
    rw [agree _ i.property _ j.property diff,zero_add] at h
    exact h
  simpa using anti_limit T c

def fits (u v : Block q) := ∀ i, thin (u i) (v i)
theorem alignment (p : Projection ι q r) (s : Finset ι) (v : Block q)
    (matched : ∀ i∈s, fits (p.main i) v) : s.card≤2*r+1 := by
  apply omitted p
  intro i hi j hj _
  exact sum_eq_zero fun k _ => thin_zero (matched i hi k) (matched j hj k)

#print axioms parity_read
#print axioms anti_limit
#print axioms omitted
#print axioms alignment
end Access


/- Greedy independent set, in a division-free form. Related vertices
include the diagonal. -/
namespace Access
open Finset
variable {ι : Type}

theorem greedy_cost (R : ι → ι → Prop) [DecidableRel R]
    (loops : ∀ i, R i i) (symm : ∀ i j, R i j → R j i)
    (d : ι → ℕ) (s : Finset ι)
    (bound : ∀ i∈s, (s.filter (R i)).card ≤ d i) (u v : ℕ) :
    ∃ J ⊆ s, (∀ i∈J, ∀ j∈J, i≠j → ¬R i j) ∧
       2*u*v*s.card≤u^2*J.card + v^2*∑ i∈s, d i := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with eq | hn
    · subst s; exact ⟨∅,by simp⟩
    obtain ⟨x,hx,low⟩ := exists_min_image s d hn
    let P := s.filter (R x)
    have sub : P⊆s := filter_subset _ _
    have live : x∈P := mem_filter.mpr ⟨hx,loops x⟩
    have strict : s \ P ⊂ s := sdiff_ssubset sub ⟨_,live⟩
    have bd : ∀ i ∈ s \ P, ((s \ P).filter (R i)).card≤d i := by
      intro i hi
      refine (card_le_card ?_).trans (bound i (sdiff_subset hi))
      exact fun j hj => mem_filter.mpr ⟨sdiff_subset (mem_filter.mp hj).1,(mem_filter.mp hj).2⟩
    obtain ⟨J,hJ,ind,paid⟩ := ih _ strict bd
    have noP : ∀ i∈J, i∉P := fun i hi => (mem_sdiff.mp (hJ hi)).2
    have inS : J ⊆ s := hJ.trans sdiff_subset
    refine ⟨insert x J,insert_subset hx inS,?_,?_⟩
    · intro i hi j hj ne
      rcases mem_insert.mp hi with rfl|h
      · rcases mem_insert.mp hj with rfl|a
        · exact False.elim (ne rfl)
        · exact fun e => noP j a (mem_filter.mpr ⟨inS a,e⟩)
      · rcases mem_insert.mp hj with rfl|a
        · exact fun e => noP i h (mem_filter.mpr ⟨inS h,symm _ _ e⟩)
        · exact ind _ h _ a ne
    · have hsq : P.card^2≤∑ i∈P, d i := by
        calc
          _ = ∑ _∈P, P.card := by simp [sq]
          _ ≤ _ := sum_le_sum fun i hi => (bound x hx).trans (low _ (sub hi))
      have c : 2*u*v*P.card≤u^2+v^2*∑ i∈P, d i := by
        have z : 2*u*(v*P.card)≤u^2+(v*P.card)^2 := by
          exact_mod_cast (show 2*(u:ℤ)*(↑v*↑P.card) ≤ (u:ℤ)^2+(↑v*↑P.card)^2 by
            nlinarith [sq_nonneg ((u:ℤ)-↑v*↑P.card)])
        nlinarith [Nat.mul_le_mul_left (v^2) hsq]
      have hxJ : x∉J := fun mem => noP _ mem live
      rw [card_insert_of_notMem hxJ,← sum_sdiff sub,← card_sdiff_add_card_eq_card sub]
      nlinarith

theorem graph_floor (R : ι → ι → Prop) [DecidableRel R]
    (loops : ∀ i, R i i) (symm : ∀ i j, R i j → R j i)
    (d : ι → ℕ) (s : Finset ι)
    (bound : ∀ i∈s, (s.filter (R i)).card≤d i)
    (α : ℕ) (ha : 0<α)
    (lim : ∀ J ⊆ s, (∀ i∈J, ∀ j∈J, i≠j → ¬R i j) → J.card≤α) :
    s.card^2 ≤ α*∑ i∈s, d i := by
  obtain ⟨J,sub,ind,paid⟩ := greedy_cost R loops symm d s bound s.card α
  have h := lim J sub ind
  apply Nat.le_of_mul_le_mul_left _ ha
  nlinarith [Nat.mul_le_mul_left (s.card^2) h]

#print axioms greedy_cost
#print axioms graph_floor
end Access


namespace Access
open Finset
variable {ι : Type} [Fintype ι] {q r : ℕ}

def active (c : Color) : ℕ := if c=0 then 0 else 1
def uses (p : Projection ι q r) (k : Fin q) : ℕ := ∑ i, active (p.main i k)
def neighbors (p : Projection ι q r) (i j : ι) :=
  i=j ∨ ∃ k, p.main i k≠0 ∧ p.main j k≠0
noncomputable instance neighborDec (p : Projection ι q r) : DecidableRel (neighbors p) := by
  classical
  unfold neighbors
  infer_instance

def degree (p : Projection ι q r) (i : ι) :=
  1+∑ k, active (p.main i k)*uses p k

theorem neighbor_count (p : Projection ι q r) (i : ι) :
    (univ.filter (neighbors p i)).card ≤ degree p i := by
  classical
  rw [card_filter]
  let z := fun j => ∑ k, active (p.main i k)*active (p.main j k)
  have h : ∀ j : ι, (if neighbors p i j then 1 else 0) ≤ (if j=i then 1 else 0)+z j := by
    intro j
    by_cases a : neighbors p i j
    · rw [ite_eq_left a]
      rcases a with eq|⟨k,x,y⟩
      · subst j; simp
      · have l : 1≤z j := by
          have e := single_le_sum (s:=univ) (f:=fun k => active (p.main i k)*active (p.main j k))
            (fun _ _ => Nat.zero_le _) (mem_univ k)
          rw [show active (p.main i k)=1 by simp [active,x],
              show active (p.main j k)=1 by simp [active,y],one_mul] at e
          exact e
        omega
    · rw [ite_eq_right a]; omega
  refine (sum_le_sum (s:=univ) (fun j _ => h j)).trans ?_
  unfold z degree uses
  rw [sum_add_distrib, sum_ite_eq',ite_eq_left (mem_univ i),sum_comm]
  simp_rw [← mul_sum]
  exact le_rfl

theorem degree_total (p : Projection ι q r) :
    ∑ i, degree p i=Fintype.card ι+∑ k, (uses p k)^2 := by
  unfold degree
  rw [sum_add_distrib,sum_comm (f:=fun i k => active (p.main i k)*uses p k)]
  simp_rw [← sum_mul,sq]
  simp [uses]

theorem overlap_floor (p : Projection ι q r) :
    (Fintype.card ι)^2 ≤ (2*r+1)*(Fintype.card ι+∑ k, (uses p k)^2) := by
  rw [← degree_total]
  have h := graph_floor (neighbors p) (fun i => Or.inl rfl)
    (fun i j e => e.elim (fun h => Or.inl h.symm)
      (fun ⟨k,x,y⟩ => Or.inr ⟨k,y,x⟩)) (degree p) univ
    (fun i _ => neighbor_count p i) (2*r+1) (by omega)
  rw [card_univ] at h
  apply h
  intro J _ ind
  apply omitted p
  intro i hi j hj ne
  apply sum_eq_zero
  intro k _
  by_cases a : p.main i k=0
  · simp [a,detC]
  have b : p.main j k=0 := by
    by_contra n
    exact ind i hi j hj ne (Or.inr ⟨k,a,n⟩)
  simp [b,detC]

theorem quadratic_floor {n : ℕ} (p : Projection ι q r) (f : Fin q → ℕ)
    (len : Fintype.card ι=2*n) (charge : ∀ k, uses p k=2*(f k+1)) :
    (2*n)^2 ≤ (2*r+1)*(2*n+4*∑ k, (f k+1)^2) := by
  have h := overlap_floor p
  rw [len] at h
  simp_rw [charge,mul_pow,← mul_sum] at h
  rw [mul_pow]
  exact h

#print axioms neighbor_count
#print axioms degree_total
#print axioms overlap_floor
#print axioms quadratic_floor
end Access


namespace Access
open Finset
variable {ι : Type} {q r : ℕ}
def palette (v : Fin 3) : Color :=
  if v=0 then (1,0) else if v=1 then (0,1) else (1,1)
def accept (x : Color) (v : Fin 3) : ℕ := if thin x (palette v) then 1 else 0

theorem color_count (x : Color) :
    (∑ v : Fin 3, accept x v)*3^active x=3 := by
  rw [Fin.sum_univ_three]
  revert x
  decide +kernel

theorem color_prob (x : Color) :
    (∑ v : Fin 3, (accept x v:ℝ)/3)=((3:ℝ)⁻¹)^active x := by
  have e := color_count x
  have c : (∑ v : Fin 3, (accept x v:ℝ))*3^active x=3 := by exact_mod_cast e
  rw [← sum_div,inv_pow]
  field_simp
  exact c

def aligned (w : Block q) (z : Fin q → Fin 3) : ℕ := ∏ k, accept (w k) (z k)
def digits (w : Block q) : ℕ := ∑ i, active (w i)

theorem match_prob (w : Block q) :
    ((3:ℝ)⁻¹)^digits w = ∑ z, (aligned w z:ℝ)/3^q := by
  unfold digits
  rw [← prod_pow_eq_pow_sum]
  simp_rw [← color_prob]
  rw [Fintype.prod_sum (κ:=fun _ : Fin q => Fin 3) (fun k j => (accept (w k) j:ℝ)/3)]
  apply sum_congr rfl
  intro z _
  simp [prod_div_distrib,aligned]

theorem match_indicator (w : Block q) (z : Fin q → Fin 3) [Decidable (fits w (palette ∘ z))] :
    aligned w z = if fits w (palette ∘ z) then 1 else 0 := by
  split
  · next h =>
      apply prod_eq_one
      intro k _
      exact ite_eq_left (h k)
  · next h =>
      unfold fits at h
      obtain ⟨k,hk⟩ := not_forall.mp h
      exact prod_eq_zero (mem_univ k) (ite_eq_right hk)

variable [Fintype ι]
theorem match_count (p : Projection ι q r) (z : Fin q → Fin 3) :
    ∑ i, aligned (p.main i) z ≤ 2*r+1 := by
  classical
  simp_rw [match_indicator]
  rw [sum_boole,Nat.cast_id]
  exact alignment p _ (palette ∘ z) (fun _ hi => (mem_filter.mp hi).2)

theorem mean_alignment (p : Projection ι q r) :
    (∑ i, ((3:ℝ)⁻¹)^digits (p.main i)) ≤ 2*r+1 := by
  simp_rw [match_prob]
  rw [sum_comm]
  calc
    _ ≤ ∑ _ : Fin q → Fin 3, ((2:ℝ)*r+1)/3^q := by
        apply sum_le_sum
        intro z _
        rw [← sum_div]
        exact div_le_div_of_nonneg_right (by exact_mod_cast match_count p z) (by positivity)
    _ = _ := by
        rw [sum_const,card_univ,Fintype.card_fun,Fintype.card_fin,Fintype.card_fin,nsmul_eq_mul]
        push_cast
        field_simp

theorem digits_sum (p : Projection ι q r) :
    ∑ i, digits (p.main i)=∑ k, uses p k := by
  unfold digits uses
  rw [sum_comm]

#print axioms color_count
#print axioms color_prob
#print axioms match_prob
#print axioms match_indicator
#print axioms match_count
#print axioms mean_alignment
#print axioms digits_sum
end Access


namespace Access
open Finset
variable {ι : Type} [Fintype ι] {q r : ℕ}
theorem log_count (w : ι → ℕ) {B : ℝ} (pos : 0<B)
    (cap : ∑ i, ((3:ℝ)⁻¹)^w i ≤ B) (hn : 0<Fintype.card ι) :
    (Fintype.card ι:ℝ)*Real.log ((Fintype.card ι:ℝ)/B) ≤
      ↑(∑ i,w i)*Real.log 3 := by
  let z : ℝ := Fintype.card ι/B
  have zp : 0<z := by unfold z; positivity
  have term : ∀ i, Real.log z-(w i:ℝ)*Real.log 3≤z*((3:ℝ)⁻¹)^w i-1 := by
    intro i
    have e := Real.log_le_sub_one_of_pos (by positivity : 0<z*((3:ℝ)⁻¹)^w i)
    rw [Real.log_mul zp.ne' (by positivity),Real.log_pow,Real.log_inv] at e
    linarith
  have h := sum_le_sum (s:=univ) (fun i _ => term i)
  rw [sum_sub_distrib,sum_sub_distrib,← mul_sum,← sum_mul,sum_const,sum_const,
    card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
  have lim := mul_le_mul_of_nonneg_left cap zp.le
  rw [show z*B=↑(Fintype.card ι) by unfold z; field_simp] at lim
  rw [Nat.cast_sum]
  change ↑(Fintype.card ι)*Real.log z≤_
  linarith

theorem logarithmic_floor (p : Projection ι q r) (f : Fin q → ℕ)
    {n : ℕ} (hn : 0<n) (size : Fintype.card ι=2*n)
    (charge : ∀ k, uses p k = 2*(f k+1)) :
    (n:ℝ)*Real.log ((2:ℝ)*n/(2*r+1)) ≤ (↑(∑ k, f k)+(q:ℝ))*Real.log 3 := by
  have e := log_count _ (by positivity : (0:ℝ)<2*r+1) (mean_alignment p) (by omega)
  rw [digits_sum,size] at e
  simp_rw [charge,← mul_sum,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
    smul_eq_mul,mul_one] at e
  push_cast at e ⊢
  linarith

theorem maximum_floor (p : Projection ι q r) (f : Fin q → ℕ)
    {n K : ℕ} (size : Fintype.card ι=2*n)
    (charge : ∀ k, uses p k = 2*(f k+1)) (cap : ∀ k, f k≤K) :
    (2*n)^2 ≤ (2*r+1)*(2*n+4*q*(K+1)^2) := by
  have h := quadratic_floor p f size charge
  have up : (∑ k, (f k+1)^2) ≤ ∑ _ : Fin q, (K+1)^2 := by
    exact sum_le_sum fun i _ => Nat.pow_le_pow_left (Nat.add_le_add_right (cap i) _) _
  rw [sum_const,card_univ,Fintype.card_fin,smul_eq_mul] at up
  rw [mul_assoc 4 q]
  exact h.trans (Nat.mul_le_mul_left _ (Nat.add_le_add_left (Nat.mul_le_mul_left _ up) _))

#print axioms log_count
#print axioms logarithmic_floor
#print axioms maximum_floor
end Access

