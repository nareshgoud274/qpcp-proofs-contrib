import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases

/- Height at 1, allowing a zero polynomial in some colors.
A prefix sum divides by X-1 on even words. A suffix sum is X
times the same quotient. -/
namespace Sweep
open Polynomial
abbrev Word := Polynomial (ZMod 2)
noncomputable def t : Word := X - C 1

def level (d : ℕ) (x : Word) : Prop := t^d ∣ x
def front (d : ℕ) (x : Word) : Prop := level d x ∧ ¬level (d+1) x

theorem t_ne : t ≠ 0 := X_sub_C_ne_zero 1

theorem lower {p q : ℕ} (le : p ≤ q) {x : Word} (h : level q x) :
    level p x := dvd_trans (pow_dvd_pow t le) h

theorem zero_level (x : Word) : level 0 x := by simp [level]
theorem field_zero {x : Word} : level 1 x ↔ x.eval 1 = 0 := by
  simp only [level,pow_one,t,dvd_iff_isRoot,IsRoot]

theorem root_front (x : Word) (nz : x ≠ 0) :
    front (rootMultiplicity 1 x) x := by
  simp only [front,level,t,← le_rootMultiplicity_iff nz]
  omega

theorem quotient_level {x : Word} (h : ℕ) :
    level (h+1) (t*x) ↔ level h x := by
  unfold level
  rw [pow_succ',mul_dvd_mul_iff_left t_ne]

theorem times_X {x : Word} (h : ℕ) : level h (X*x) ↔ level h x := by
  by_cases hz : x=0
  · simp [hz]
  have hn : X*x≠0 := mul_ne_zero X_ne_zero hz
  have hx : rootMultiplicity (1 : ZMod 2) X = 0 :=
    rootMultiplicity_eq_zero (by simp [IsRoot])
  simp only [level,t,← le_rootMultiplicity_iff hn,← le_rootMultiplicity_iff hz,
    rootMultiplicity_mul hn,hx,zero_add]

theorem shifted_level {a b : Word} {h : ℕ} (eq : a=t*b)
    (high : level (h+1) a) (v : Word) (alt : v=b ∨ v=X*b) : level h v := by
  rw [eq,quotient_level] at high
  rcases alt with rfl | rfl
  · exact high
  · exact (times_X h).mpr high

theorem shifted_front {a b : Word} {h : ℕ} (eq : a=t*b)
    (high : front (h+1) a) (v : Word) (alt : v=b ∨ v=X*b) : front h v := by
  refine ⟨shifted_level eq high.1 v alt, ?_⟩
  intro hv
  apply high.2
  rw [eq,quotient_level]
  rcases alt with rfl | rfl
  · exact hv
  · exact (times_X _).mp hv

theorem front_add {x z : Word} {h : ℕ} (hx : level (h+1) x) (hz : front h z) :
    front h (x+z) := by
  refine ⟨dvd_add (lower (by omega : h ≤ h+1) hx) hz.1, ?_⟩
  intro hi
  apply hz.2
  simpa only [level, add_sub_cancel_left] using (dvd_sub hi hx)

#print axioms t_ne
#print axioms lower
#print axioms zero_level
#print axioms field_zero
#print axioms root_front
#print axioms quotient_level
#print axioms times_X
#print axioms shifted_level
#print axioms shifted_front
#print axioms front_add
end Sweep




/- A triple with a first nonzero color at Taylor order h.
Only the first such color will be used as a pivot. -/
namespace Sweep
open Polynomial Finset
abbrev Color := Fin 3
abbrev Triple := Color → Word

def atLevel (h : ℕ) (x : Triple) : Prop := ∀ i, level h (x i)
def first (h : ℕ) (x : Triple) : Prop := atLevel h x ∧ ¬ atLevel (h+1) x

theorem earliest (x : Triple) (nz : x ≠ 0) : ∃ h, first h x := by
  classical
  have start : ∃ i, x i ≠ 0 := by
    by_contra! h
    exact nz (funext h)
  obtain ⟨i,hi⟩ := start
  have ex : ∃ h, ¬atLevel (h+1) x :=
    ⟨_,fun a => (root_front _ hi).2 (a i)⟩
  refine ⟨Nat.find ex,?_,Nat.find_spec ex⟩
  generalize he : Nat.find ex = n
  cases n with
  | zero => exact fun j => zero_level _
  | succ d =>
    have prev := Nat.find_min ex (m := d) (by omega)
    exact not_not.mp prev

theorem first_ge {x : Triple} {h k : ℕ} (e : first h x) (high : atLevel k x) :
    k ≤ h := by
  by_contra! big
  exact e.2 (fun i => lower big (high i))

theorem first_equal {x : Triple} {h k : ℕ} (a : first h x) (b : first k x) :
    h=k := le_antisymm (first_ge b a.1) (first_ge a b.1)

structure Pivot (h : ℕ) (x : Triple) (p : Color) : Prop where
  high : atLevel h x
  sharp : front h (x p)
  least : ∀ i, front h (x i) → p ≤ i

theorem has_pivot {x : Triple} {h : ℕ} (f : first h x) : ∃ p, Pivot h x p := by
  classical
  let L := univ.filter (fun p => front h (x p))
  have e : L.Nonempty := by
    obtain ⟨i,hi⟩ := not_forall.mp f.2
    exact ⟨i,mem_filter.mpr ⟨mem_univ _,f.1 i,hi⟩⟩
  exact ⟨L.min' e, f.1,(mem_filter.mp (min'_mem L e)).2,
    fun i hi => min'_le L _ (mem_filter.mpr ⟨mem_univ _,hi⟩)⟩

theorem pivot_first {x : Triple} {h : ℕ} {p : Color} (f : Pivot h x p) : first h x :=
  ⟨f.high,fun a => f.sharp.2 (a p)⟩

theorem pivot_unique {x : Triple} {h : ℕ} {p q : Color} (a : Pivot h x p)
    (b : Pivot h x q) : p=q := le_antisymm (a.least _ b.sharp) (b.least _ a.sharp)

theorem first_or_higher {x : Triple} (h : ℕ) :
    (∃ k, k < h ∧ first k x) ∨ atLevel h x := by
  by_cases hx : x=0
  · exact Or.inr (fun i => by rw [hx]; exact dvd_zero _)
  obtain ⟨k,hk⟩ := earliest x hx
  rcases lt_or_ge k h with lt|ge
  · exact Or.inl ⟨k,lt,hk⟩
  · exact Or.inr (fun i => lower ge (hk.1 i))

#print axioms earliest
#print axioms first_ge
#print axioms first_equal
#print axioms has_pivot
#print axioms pivot_first
#print axioms pivot_unique
#print axioms first_or_higher
end Sweep



/- The choice of inclusive prefix or suffix depends on the order of
the two colors. For all contributing inputs exactly one is needed. -/
namespace Sweep
open Polynomial

abbrev Motion := Color → Color → Word → Word
def Split (f : Motion) : Prop :=
  ∀ i j b, f i j (t*b)=b ∨ f i j (t*b)=X*b

variable (f : Motion)

noncomputable def change (p q : Color) (x : Triple) : Triple := fun i =>
  if i=q then f p q (x p) else if i=p then f q p (x q) else 0

noncomputable def jump (p q : Color) (x y : Triple) : Triple := y + change f p q x

theorem split_level (hf : Split f) (p q : Color) (a : Word) {h : ℕ}
    (hi : level (h+1) a) : level h (f p q a) := by
  obtain ⟨b,hb⟩ := lower (by omega : 1 ≤ h+1) hi
  rw [pow_one] at hb
  exact shifted_level hb hi _ (by rw [hb]; exact hf p q _)

theorem split_front (hf : Split f) (p q : Color) (a : Word) {h : ℕ}
    (hi : front (h+1) a) : front h (f p q a) := by
  obtain ⟨b,hb⟩ := lower (by omega : 1 ≤ h+1) hi.1
  rw [pow_one] at hb
  exact shifted_front hb hi _ (by rw [hb]; exact hf p q _)

variable {x y z : Triple} {h : ℕ} {p q : Color}

theorem change_level (hf : Split f) (hx : atLevel (h+1) x) :
    atLevel h (change f p q x) := by
  intro i
  unfold change
  split
  · exact split_level f hf _ _ _ (hx _)
  split
  · exact split_level f hf _ _ _ (hx _)
  · exact dvd_zero _

theorem front_color (hf : Split f) (hx : Pivot (h+1) x p)
    (hy : atLevel (h+1) y) (q : Color) : front h (jump f p q x y q) := by
  simp only [jump,Pi.add_apply,change,ite_true]
  exact front_add (hy q) (split_front f hf _ _ _ hx.sharp)

theorem jump_front (hf : Split f) (hx : Pivot (h+1) x p)
    (hy : atLevel (h+1) y) (q : Color) : first h (jump f p q x y) := by
  refine ⟨fun i => dvd_add (lower (by omega : h ≤ h+1) (hy i))
    (change_level f hf hx.high i),?_⟩
  exact fun all => (front_color f hf hx hy q).2 (all q)

theorem other_colors (hy : atLevel (h+1) y) {j : Color} (a : j≠p) (b : j≠q) :
    level (h+1) (jump f p q x y j) := by
  simpa only [jump,Pi.add_apply,change,ite_eq_right b,ite_eq_right a,add_zero] using hy j

theorem two_children (hf : Split f) (hx : Pivot (h+1) x p)
    (hy : atLevel (h+1) y) (hz : atLevel (h+1) z)
    (neq : q ≠ p) {r : Color} (same : jump f p q x y=jump f p r x z) :
    q=r ∧ y=z := by
  have eq : q=r := by
    by_contra hqr
    have low := front_color f hf hx hy q
    rw [same] at low
    exact low.2 (other_colors f hz neq hqr)
  subst r
  exact ⟨rfl,add_right_cancel same⟩

#print axioms split_level
#print axioms split_front
#print axioms change_level
#print axioms front_color
#print axioms jump_front
#print axioms other_colors
#print axioms two_children
end Sweep



/- Each target of a selected edge identifies the moving side, the
original height and pivot, the second color, and both parent triples. -/
namespace Sweep

structure Move where
  x : Triple
  y : Triple
  h : ℕ
  p : Color
  q : Color
  dir : Bool
  firstHit : Pivot (h+1) x p
  secondHigh : atLevel (h+1) y
  other : q ≠ p

def place (b : Bool) (x y : Triple) : Triple × Triple :=
  if b then (y,x) else (x,y)

def source (u : Move) := place u.dir u.x u.y

noncomputable def dest (f : Motion) (u : Move) :=
  place u.dir u.x (jump f u.p u.q u.x u.y)

theorem split_pair {b : Bool} {x y v w : Triple} :
    place b x y = place b v w ↔ x=v ∧ y=w := by
  cases b <;> simp [place,and_comm]

variable (f : Motion)

theorem same_dir (hf : Split f) {u v : Move} (eq : dest f u=dest f v) :
    u.dir=v.dir := by
  have a := jump_front f hf u.firstHit u.secondHigh u.q
  have b := jump_front f hf v.firstHit v.secondHigh v.q
  have no : u.x=jump f v.p v.q v.x v.y → jump f u.p u.q u.x u.y=v.x → False := by
    intro h1 h2
    have a1 := u.firstHit.high
    have b1 := v.firstHit.high
    rw [h1] at a1
    rw [← h2] at b1
    have e1 := first_ge b a1
    have e2 := first_ge a b1
    omega
  unfold dest at eq
  cases x : u.dir <;> cases y : v.dir <;> simp [place,x,y] at eq ⊢
  · exact no eq.1 eq.2
  · exact no eq.2 eq.1

theorem target_injective (hf : Split f) : Function.Injective (dest f) := by
  intro u v eq
  have dir := same_dir f hf eq
  unfold dest at eq
  rw [dir,split_pair] at eq
  rcases u with ⟨x,y,h,p,q,d,a,b,c⟩
  rcases v with ⟨v,w,k,r,s,e,A,B,C⟩
  simp only at eq dir
  obtain ⟨xx,zz⟩ := eq
  subst v
  subst e
  have h1 : h=k := Nat.succ.inj (first_equal (pivot_first a) (pivot_first A))
  subst k
  have p1 := pivot_unique a A
  subst r
  obtain ⟨q1,y1⟩ := two_children f hf a b B c zz
  subst s
  subst w
  rfl

theorem target_lower {u : Move} (hf : Split f) :
    ¬ (atLevel (u.h+1) (dest f u).1 ∧ atLevel (u.h+1) (dest f u).2) := by
  have no := (jump_front f hf u.firstHit u.secondHigh u.q).2
  cases hd : u.dir <;> simp [dest,place,hd,no]

theorem children_distinct (hf : Split f) (u v : Move) (neq : u.q ≠ v.q) :
    dest f u ≠ dest f v := by
  intro h
  exact neq (congrArg Move.q (target_injective f hf h))

#print axioms split_pair
#print axioms same_dir
#print axioms target_injective
#print axioms target_lower
#print axioms children_distinct
end Sweep



/- The prefix and suffix operations of a triangular binary form.
Here a bit stream is a function on natural indices read below m. -/
namespace Sweep
open Polynomial Finset
abbrev Bit := ZMod 2
abbrev Seq := ℕ → Bit

noncomputable def series (a : Seq) (m : ℕ) : Word :=
  ∑ i ∈ range m, C (a i)*X^i
def tally (a : Seq) (m : ℕ) : Bit := ∑ i ∈ range m, a i
def headSum (a : Seq) (i : ℕ) := tally a (i+1)
def tailSum (a : Seq) (m i : ℕ) := tally a m - tally a i

theorem characteristic (x : Bit) : x+x=0 := by
  rw [← two_mul]
  have ht : (2:Bit)=0 := by decide
  rw [ht,zero_mul]

theorem minus_bit (x : Bit) : -x=x := neg_eq_of_add_eq_zero_right (characteristic x)

theorem series_eval (a : Seq) (m : ℕ) :
    (series a m).eval 1 = tally a m := by
  change (evalRingHom 1) (series a m) = _
  simp [series,map_sum,tally]

theorem series_next (a : Seq) (m : ℕ) :
    series a (m+1)=series a m+C (a m)*X^m := sum_range_succ _ _

theorem tally_next (a : Seq) (m : ℕ) :
    tally a (m+1)=tally a m+a m := sum_range_succ _ _

theorem prefix_identity (a : Seq) (m : ℕ) :
    t*series (headSum a) m=series a m + C (tally a m)*X^m := by
  induction m with
  | zero => simp [series,tally]
  | succ m ih =>
    rw [series_next,series_next,mul_add,ih]
    have h : C (tally a m)+C (a m) = -C (headSum a m) := by
      rw [← map_neg,minus_bit,headSum,tally_next,map_add]
    unfold t
    rw [map_one,show tally a (m+1)=headSum a m from rfl,pow_succ]
    have h1 : C (tally a m) = -C (tally a m) := by rw [← map_neg,minus_bit]
    linear_combination -(X^m) * h + X^m * h1

theorem suffix_identity (a : Seq) (m : ℕ) :
    X*series (headSum a) m=series (tally a) m + C (tally a m)*X^m := by
  induction m with
  | zero => simp [series,tally]
  | succ m ih =>
    rw [series_next,series_next,mul_add,ih,headSum,pow_succ]
    ring

theorem prefix_even (a : Seq) (m : ℕ) (ev : tally a m=0) :
    series a m=t*series (headSum a) m := by simp [prefix_identity,ev]

theorem suffix_even (a : Seq) (m : ℕ) (ev : tally a m=0) :
    series (tailSum a m) m=X*series (headSum a) m := by
  have e : tailSum a m=tally a := by funext i; simp [tailSum,ev]
  simp [suffix_identity,ev,e]

theorem prefix_or_suffix (a : Seq) (m : ℕ) (ev : tally a m=0)
    (b : Bool) (z : Word) (eq : t*z=series a m) :
    (if b then series (headSum a) m else series (tailSum a m) m)=z ∨
    (if b then series (headSum a) m else series (tailSum a m) m)=X*z := by
  have h := mul_left_cancel₀ t_ne (eq.trans (prefix_even a m ev))
  cases b <;> simp [h,suffix_even a m ev]

#print axioms characteristic
#print axioms minus_bit
#print axioms series_eval
#print axioms series_next
#print axioms tally_next
#print axioms prefix_identity
#print axioms suffix_identity
#print axioms prefix_even
#print axioms suffix_even
#print axioms prefix_or_suffix
end Sweep



/- Comparison of a signed permutation on Pauli coefficients with the
selected directed graph. Each selected edge is charged at both endpoints
on each of two axes. -/
namespace Sweep
open Finset
variable {A B : Type*} [Fintype A] [Fintype B]

theorem inject_charge (f : A → B) (inj : Function.Injective f)
    (a : A → ℝ) (b : B → ℝ) (nn : ∀ j, 0 ≤ b j)
    (cap : ∀ i, a i ≤ b (f i)) :
    ∑ i, a i ≤ ∑ j, b j := by
  classical
  have h := sum_le_sum (s := univ) (fun i _ => cap i)
  rw [← sum_image (inj.injOn (s := (univ : Finset A)))] at h
  exact h.trans (sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun i _ _ => nn i))

theorem amplitude_loss (a b z : ℂ) (hz : ‖z‖=1) :
    (‖a‖-‖b‖)^2 ≤ ‖a-z*b‖^2 := by
  have t := abs_norm_sub_norm_le a (z*b)
  rw [norm_mul,hz,one_mul] at t
  rw [← sq_abs]
  exact pow_le_pow_left₀ (abs_nonneg _) t _

variable {E V R : Type*} [Fintype E] [Fintype V] [Fintype R]
    (src dst : E → V) (row : E → R)

def endpoint (w : E × Bool) : R × V :=
  (row w.1,if w.2 then dst w.1 else src w.1)

omit [Fintype E] [Fintype V] [Fintype R] in
theorem endpoints_injective (inj : Function.Injective dst)
    (move : R → V → V) (correct : ∀ i, move (row i) (src i)=dst i)
    (back : ∀ i, move (row i) (dst i)=src i)
    (ht : V → ℕ) (falls : ∀ i, ht (dst i)<ht (src i)) :
    Function.Injective (endpoint src dst row) := by
  rintro ⟨i,b⟩ ⟨j,c⟩ h
  cases b <;> cases c <;> simp only [endpoint,Prod.mk.injEq,ite_true,Bool.false_eq_true,
    ite_false] at h
  · have e : dst i=dst j := by rw [← correct,← correct j,h.1,h.2]
    rw [inj e]
  · have e : dst i=src j := by rw [← correct,← back j,h.1,h.2]
    have hi := falls i
    rw [h.2,e] at hi
    exact False.elim ((Nat.not_lt_of_le (falls j).le) hi)
  · have e : src i=dst j := by rw [← back,← correct j,h.1,h.2]
    have hi := falls i
    rw [h.2,e] at hi
    exact False.elim ((Nat.not_lt_of_le (falls j).le) hi)
  · rw [inj h.2]

theorem one_axis (inj : Function.Injective dst)
    (move : R → V → V) (correct : ∀ i, move (row i) (src i)=dst i)
    (back : ∀ i, move (row i) (dst i)=src i)
    (ht : V → ℕ) (falls : ∀ i, ht (dst i)<ht (src i))
    (a : V → ℂ) (z : R × V → ℂ) (unit : ∀ x, ‖z x‖=1) :
    2*(∑ i, (‖a (src i)‖-‖a (dst i)‖)^2) ≤
      ∑ x : R × V, ‖a x.2-z x*a (move x.1 x.2)‖^2 := by
  have g := endpoints_injective src dst row inj move correct back ht falls
  let e := fun x : E × Bool => (‖a (src x.1)‖-‖a (dst x.1)‖)^2
  have he : ∑ x, e x=2*(∑ i, (‖a (src i)‖-‖a (dst i)‖)^2) := by
    rw [Fintype.sum_prod_type]
    simp only [e,Fintype.sum_bool]
    rw [sum_add_distrib,two_mul]
  rw [← he]
  apply inject_charge _ g _ _ (fun _ => sq_nonneg _)
  rintro ⟨i,b⟩
  cases b <;> simp only [e,endpoint,ite_true,Bool.false_eq_true,ite_false,correct,back]
  · exact amplitude_loss _ _ _ (unit _)
  · rw [← neg_sq,neg_sub]
    exact amplitude_loss _ _ _ (unit _)

#print axioms inject_charge
#print axioms amplitude_loss
#print axioms endpoints_injective
#print axioms one_axis
end Sweep



/- Two outgoing, at most one incoming. The rational Young parameter
3/4 keeps the coefficients exact. -/
namespace Sweep
open Finset

theorem slope (x y : ℝ) :
    x^2/4-y^2/3 ≤ (x-y)^2 := by nlinarith [sq_nonneg (3*x-4*y)]

variable {V I R : Type*} [Fintype V] [Fintype I] [Fintype R]
    (parent : I → V) (child : I × Bool → V)
    (a : V → ℂ)

def father (x : I × Bool) := parent x.1

omit [Fintype V] in
theorem two_arcs :
    ∑ x, ‖a (father parent x)‖^2=2*∑ i, ‖a (parent i)‖^2 := by
  rw [Fintype.sum_prod_type]
  simp only [father,Fintype.sum_bool]
  rw [sum_add_distrib,two_mul]

omit [Fintype V] in
theorem tree_bound (inj : Function.Injective child)
    (W : Finset V) (inside : ∀ i, child i ∈ W)
    (B : ℝ) (bmass : 0 ≤ B)
    (parts : (∑ x ∈ W, ‖a x‖^2)=B+∑ i, ‖a (parent i)‖^2) :
    (∑ x ∈ W, ‖a x‖^2)/12 ≤ B+
                (∑ i, (‖a (father parent i)‖-‖a (child i)‖)^2)/2 := by
  classical
  have c : ∑ i, ‖a (child i)‖^2 ≤ ∑ x ∈ W, ‖a x‖^2 := by
    have incl : univ.image child ⊆ W := by
      intro i hi
      obtain ⟨j,_,rfl⟩ := mem_image.mp hi
      exact inside j
    have h := sum_le_sum_of_subset_of_nonneg (f := fun x => ‖a x‖^2)
      incl (fun i _ _ => sq_nonneg _)
    rwa [sum_image inj.injOn] at h
  have t := sum_le_sum (s := univ) (fun i _ =>
    slope (‖a (father parent i)‖) (‖a (child i)‖))
  rw [sum_sub_distrib,← sum_div,← sum_div,two_arcs] at t
  linarith

noncomputable def loss (a : V → ℂ) (m : R → V → V) (z : R × V → ℂ) :=
  ∑ x : R × V, ‖a x.2-z x*a (m x.1 x.2)‖^2

theorem pattern (inj : Function.Injective child)
    (W : Finset V) (inside : ∀ i, child i ∈ W) (B : ℝ) (bmass : 0 ≤ B)
    (parts : (∑ x ∈ W, ‖a x‖^2)=B+∑ i, ‖a (parent i)‖^2)
    (row : I × Bool → R) (m : Bool → R → V → V) (z : Bool → R × V → ℂ)
    (correct : ∀ b i, m b (row i) (father parent i)=child i)
    (back : ∀ b i, m b (row i) (child i)=father parent i)
    (ht : V → ℕ) (falls : ∀ i, ht (child i)<ht (father parent i))
    (unit : ∀ b x, ‖z b x‖=1) :
    (∑ x ∈ W, ‖a x‖^2)/12 ≤
        B+(loss a (m false) (z false)+loss a (m true) (z true))/8 := by
  have h := fun b => one_axis (father parent) child row inj (m b) (correct b)
    (back b) ht falls a (z b) (unit b)
  unfold loss
  linarith [tree_bound parent child a inj W inside B bmass parts,h false,h true]

theorem assemble (target endCost seedCost u v : V → ℝ)
    (cover : ∀ x, target x ≤ endCost x + seedCost x + u x + v x)
    (en : ∀ x, 0 ≤ endCost x) (sn : ∀ x, 0 ≤ seedCost x)
    (patternA patternB : ℝ)
    (left : (∑ x, u x)/12 ≤ patternA) (right : (∑ x, v x)/12 ≤ patternB) :
    (∑ x, target x)/312 ≤
      ((∑ x, endCost x)+(∑ x, seedCost x)+patternA+patternB)/26 := by
  have h := sum_le_sum (s := univ) (fun x _ => cover x)
  simp only [sum_add_distrib] at h
  linarith [sum_nonneg (s := univ) (fun x _ => en x),
    sum_nonneg (s := univ) (fun x _ => sn x)]

#print axioms slope
#print axioms two_arcs
#print axioms tree_bound
#print axioms pattern
#print axioms assemble
end Sweep



/- Exact binary labels of the readout. Let a seed memory axis be X
for false, Y for true. X negates the second, B interchanges the two. -/
namespace Sweep
open Finset

def tri (u v : Seq) (n : ℕ) : Bit :=
  ∑ j ∈ range n, headSum u j * v j

def pair (u v : Seq) (n : ℕ) : Bit :=
  ∑ j ∈ range n, u j*v j

theorem head_add (x y : Seq) (j : ℕ) :
    headSum (x+y) j=headSum x j+headSum y j := by simp [headSum,tally,sum_add_distrib]

theorem tail_as_filter (x : Seq) (m j : ℕ) (hj : j < m) :
    tailSum x m j = ∑ i ∈ (range m).filter (fun i => j ≤ i), x i := by
  unfold tailSum tally
  have sub : range j ⊆ range m := range_mono hj.le
  rw [← sum_sdiff_eq_sub sub]
  congr 1
  ext i
  simp

theorem tri_transpose (u v : Seq) (n : ℕ) :
    tri u v n = pair u (tailSum v n) n := by
  unfold tri pair
  have e : ∀ j ∈ range n, headSum u j*v j =
      ∑ i ∈ range n, if i ≤ j then u i *v j else 0 := by
    intro j hj
    rw [← sum_filter]
    have h : (range n).filter (fun i => i ≤ j)=range (j+1) := by
      ext i
      simp only [mem_filter,mem_range]
      rw [mem_range] at hj
      omega
    rw [h,headSum,tally,sum_mul]
  rw [sum_congr rfl e,sum_comm]
  apply sum_congr rfl
  intro i hi
  rw [← sum_filter,tail_as_filter v n i (mem_range.mp hi),mul_sum]

theorem polarization (x y a b : Seq) (n : ℕ) :
    tri (x+a) (y+b) n = tri x y n + tri a b n +
      pair (headSum a) y n + pair x (tailSum b n) n := by
  have h : tri (x+a) (y+b) n =
      tri x y n + tri a b n + tri a y n + tri x b n := by
    unfold tri
    simp only [← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    rw [head_add,Pi.add_apply]
    ring
  rw [h,tri_transpose x b n]
  rfl

def sign (a : Bit) : ℝ := if a=0 then 1 else -1
theorem sign_bool (a : Bit) : a=0 ∨ a=1 := by
  have : ∀ a : Bit, a=0 ∨ a=1 := by decide
  exact this a

theorem sign_add (a b : Bit) : sign (a+b)=sign a * sign b := by
  rcases sign_bool a with rfl|rfl <;> rcases sign_bool b with rfl|rfl <;>
    norm_num [sign,characteristic]
  decide

structure Frame where
  axis : Bit
  phase : Bit

def controlX (a : Bit) (p : Frame) := Frame.mk p.axis (p.phase+p.axis*a)
def controlB (a : Bit) (p : Frame) := Frame.mk (p.axis+a) p.phase

def pull (x y : Seq) : ℕ → Frame → Frame
  | 0, w => w
  | n+1, w => pull x y n (controlX (x n) (controlB (y n) w))

theorem final_axes (x y : Seq) (n : ℕ) (w : Frame) :
    pull x y n w = Frame.mk (w.axis+tally y n)
                   (w.phase+w.axis*tally x n+tri x y n) := by
  induction n generalizing w with
  | zero => simp [pull,tally,tri]
  | succ n ih =>
    rw [pull,ih,tally_next,tally_next]
    have add : tri x y (n+1) = tri x y n+(tally x n+x n)*y n := by
      rw [tri,sum_range_succ,headSum,tally_next]
      rfl
    rw [add]
    simp only [controlX,controlB]
    congr 1 <;> ring

#print axioms head_add
#print axioms tail_as_filter
#print axioms tri_transpose
#print axioms polarization
#print axioms sign_bool
#print axioms sign_add
#print axioms final_axes
end Sweep



/- A pair of staggered edge tests sees all physical Paulis outside
the seed once the last data site is included. -/
namespace Sweep
open Finset

theorem edge_positions (m j : ℕ) (h : j < 6*m) :
    (∃ i < 3*m, j=2*i) ∨ (∃ i < 3*m, j=2*i+1) := by
  rcases Nat.even_or_odd j with e|o
  · obtain ⟨k,hk⟩ := e
    exact Or.inl ⟨k,by omega,by omega⟩
  · obtain ⟨k,hk⟩ := o
    exact Or.inr ⟨k,by omega,hk⟩

theorem silent (x z : Seq) (m : ℕ) (last : x (6*m)=0 ∧ z (6*m)=0)
    (a : ∀ j < 3*m, z (2*j)+z (2*j+1)=0 ∧ x (2*j)+z (2*j)+z (2*j+1)=0)
    (b : ∀ j < 3*m, z (2*j+1)+z (2*j+2)=0 ∧ x (2*j+1)+z (2*j+1)+z (2*j+2)=0) :
    ∀ j ≤ 6*m, x j=0 ∧ z j=0 := by
  have h : ∀ j < 6*m, x j=0 ∧ z j=z (j+1) := by
    intro j hj
    have eq : z j+z (j+1)=0 ∧ x j+z j+z (j+1)=0 := by
      rcases edge_positions m j hj with ⟨i,hi,rfl⟩|⟨i,hi,rfl⟩
      · exact a i hi
      · exact b i hi
    have e2 := eq.2
    rw [add_assoc,eq.1,add_zero] at e2
    exact ⟨e2,by rw [eq_neg_of_add_eq_zero_left eq.1,minus_bit]⟩
  have zz : ∀ j ≤ 6*m, z j=z 0 := by
    intro j hj
    induction j with
    | zero => rfl
    | succ n ih => exact (h _ hj).2.symm.trans (ih (by omega))
  intro j hj
  rcases hj.eq_or_lt with e | l
  · exact e.symm ▸ last
  exact ⟨(h j l).1,(zz j l.le).trans ((zz _ le_rfl).symm.trans last.2)⟩

theorem tally_add (x y : Seq) (m : ℕ) :
    tally (x+y) m = tally x m + tally y m := by simp [tally,sum_add_distrib]

theorem interior_transport (x y a b : Seq) (n : ℕ)
    (fa : tally a n=0) (fb : tally b n=0) (w : Frame) :
    (pull (x+a) (y+b) n w).axis=(pull x y n w).axis ∧
    (pull (x+a) (y+b) n w).phase = (pull x y n w).phase + tri a b n +
      pair (headSum a) y n + pair x (tailSum b n) n := by
  simp only [final_axes,tally_add,fa,fb,add_zero,polarization]
  simp [add_assoc]

#print axioms edge_positions
#print axioms silent
#print axioms tally_add
#print axioms interior_transport
end Sweep



/- The determinant controls transverse growth at a parity-preserving
contact. Entries are the four entries of the even-to-odd block in
the orders 00,11 and 01,10. -/
namespace Sweep
open scoped ComplexConjugate
noncomputable def strength (u : ℂ) := (1-u.re)/2
noncomputable def frob (p q r s : ℂ) := ‖p‖^2+‖q‖^2+‖r‖^2+‖s‖^2

theorem real_sq (a : ℂ) : ‖a‖^2=a.re^2+a.im^2 := by
  rw [Complex.sq_norm,Complex.normSq_apply]
  ring

theorem split_det (p q r s : ℂ) :
    ‖p-conj s‖^2+‖q+conj r‖^2=frob p q r s-2*(p*s-q*r).re := by
  simp only [frob,real_sq,Complex.sub_re,Complex.add_re,Complex.sub_im,Complex.add_im,
    Complex.conj_re,Complex.conj_im,Complex.mul_re]
  ring

theorem transverse_growth (p q r s u : ℂ) (v : ℝ)
    (weight : frob p q r s=2*v) (det : p*s-q*r=(v:ℂ)*u) :
    ‖p-conj s‖^2/4 ≤ v*strength u := by
  have h := split_det p q r s
  rw [weight,det,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im] at h
  unfold strength
  linarith [sq_nonneg ‖q+conj r‖]

theorem leak_coefficients (x y a b : ℝ) (p s : ℂ)
    (pr : p.re=x+a) (pi : p.im= -y-b)
    (sr : s.re=x-a) (si : s.im=y-b) :
    ‖p-conj s‖^2/4 = a^2+b^2 := by
  simp only [real_sq,Complex.sub_re,Complex.sub_im,Complex.conj_re,Complex.conj_im,pr,pi,sr,si]
  ring

theorem strength_range (u : ℂ) (un : ‖u‖=1) : 0 ≤ strength u ∧ strength u ≤ 1 := by
  have h := real_sq u
  rw [un] at h
  unfold strength
  constructor <;> nlinarith [sq_nonneg u.im]

theorem strength_chord (u : ℂ) (un : ‖u‖=1) : ‖1-u‖^2 = 4*strength u := by
  have h := real_sq u
  rw [un] at h
  simp only [real_sq,strength,Complex.sub_re,Complex.sub_im,Complex.one_re,Complex.one_im]
  linarith

theorem sandwich_det (x y u v a b c d : ℂ) (r s : ℂ) :
    (conj x*r*a+conj u*s*c)*(conj y*r*b+conj v*s*d) -
      (conj x*r*b+conj u*s*d)*(conj y*r*a+conj v*s*c) =
    conj (x*v-y*u)*(r*s)*(a*d-b*c) := by
  simp only [map_sub,map_mul]
  ring

theorem phase_ratio (e o : ℂ) (v : ℝ) (he : ‖e‖=1) :
    conj e*(v:ℂ)*o=(v:ℂ)*(o/e) := by
  have hz : e ≠ 0 := by intro h; simp [h] at he
  have h : e*conj e=1 := by rw [Complex.mul_conj,← Complex.sq_norm,he]; norm_num
  field_simp
  linear_combination (v:ℂ)*o*h

#print axioms real_sq
#print axioms split_det
#print axioms transverse_growth
#print axioms leak_coefficients
#print axioms strength_range
#print axioms strength_chord
#print axioms sandwich_det
#print axioms phase_ratio
end Sweep



/- Bookkeeping for the full reverse pass on three orthogonal output
axes. Each suffix Pauli is treated as a separate coefficient. -/
namespace Sweep
open Finset
theorem pair_step (p q r s u : ℂ) (v z w score : ℝ)
    (weight : frob p q r s=2*v) (det : p*s-q*r=(v:ℂ)*u)
    (even : w ≤ 2*z) (out : score = w+v+2*(‖p-star s‖^2/4)) :
    score ≤ 2*z+v+2*strength u*v := by
  have e : star s=starRingEnd ℂ s := rfl
  rw [e] at out
  linarith [transverse_growth p q r s u v weight det]

theorem qubit_bill {u x y z : ℝ} (unit : u+x+y+z=1) (nn : 0 ≤ u) :
    (y+z)+(x+z)+(x+y) ≤ 2 := by linarith

theorem pass_step {J : Type*} [Fintype J]
    (before after odd : J → ℝ) (p : ℝ) (hp : 0 ≤ p)
    (move : ∀ j, after j ≤ before j+2*p*odd j)
    (mass : ∑ j, odd j ≤ 2) :
    ∑ j, after j ≤ (∑ j, before j)+4*p := by
  have e := sum_le_sum (s := univ) (fun j _ => move j)
  rw [sum_add_distrib,← mul_sum] at e
  linarith [mul_le_mul_of_nonneg_left mass hp]

theorem total_score (f p : ℕ → ℝ) (n : ℕ) (beginning : f 0 ≤ 4)
    (step : ∀ j < n, f (j+1) ≤ f j + 4*p j) :
    f n ≤ 4+4*∑ j ∈ range n, p j := by
  have h := sum_le_sum (s := range n) (fun j hj =>
    show f (j+1)-f j ≤ 4*p j by linarith [step j (mem_range.mp hj)])
  rw [sum_range_sub,← mul_sum] at h
  linarith

theorem transverse_total {J I : Type*} [Fintype J] [Fintype I]
    (weights : J → ℝ) (hit : J → I → ℝ) :
    ∑ i, ∑ j, hit j i * weights j =
    ∑ j, (∑ i, hit j i) * weights j := by rw [sum_comm]; simp only [sum_mul]

theorem qubit_distance {s t c : ℝ} (total : c=s+t)
    (x y z : ℝ) (expand : t=x+y+z) :
    (4*(y+z)+4*(x+z)+4*(x+y))/8=c-s := by linarith

theorem budget {J : Type*} [Fintype J] (p phase error : J → ℝ) (n : ℝ)
    (hn : 0 < n) (positive : ∀ j, 0 ≤ p j) (normalized : ∑ j, p j=1)
    (bound : ∀ j, n*error j ≤ 4+4*phase j) :
    ∑ j, p j * error j ≤ (4+4*∑ j, p j*phase j)/n := by
  apply (le_div_iff₀ hn).mpr
  have h : ∀ j, (p j*error j)*n ≤ 4*p j + 4*(p j*phase j) := by
    intro j
    linarith [mul_le_mul_of_nonneg_left (bound j) (positive j)]
  have e := sum_le_sum (s := univ) (fun j _ => h j)
  rw [← sum_mul,sum_add_distrib,← mul_sum,← mul_sum,normalized] at e
  simpa only [mul_one] using e

#print axioms pair_step
#print axioms qubit_bill
#print axioms pass_step
#print axioms total_score
#print axioms transverse_total
#print axioms qubit_distance
#print axioms budget
end Sweep



/- A contraction on discarded registers commutes with the final
measurement. On the input vector only its difference from the physical
flip can increase the root cost. -/
namespace Sweep
open Finset

theorem root_cost {E : Type*} [NormedAddCommGroup E]
    (test garbage : E → E) (x y : E)
    (commute : test (garbage x)=garbage (test x))
    (cheap : ‖garbage (test x)‖ ≤ ‖test x‖)
    (contract : ‖test y-test (garbage x)‖ ≤ ‖y-garbage x‖) :
    ‖test y‖ ≤ ‖test x‖+‖y-garbage x‖ := by
  rw [← commute] at cheap
  have h := norm_le_norm_sub_add (test y) (test (garbage x))
  linarith

variable {J : Type*} [Fintype J]

theorem weighted_cauchy (p x y : J → ℝ) (nn : ∀ j, 0 ≤ p j) :
    (∑ j, p j * (x j*y j))^2 ≤ (∑ j, p j * (x j)^2)*(∑ j, p j * (y j)^2) := by
  let f := fun j => Real.sqrt (p j)*x j
  let g := fun j => Real.sqrt (p j)*y j
  have h := sum_mul_sq_le_sq_mul_sq univ f g
  have fg : ∀ j, f j*g j=p j*(x j*y j) := by
    intro j
    unfold f g
    rw [mul_mul_mul_comm,← sq,Real.sq_sqrt (nn j)]
  simpa only [fg,f,g,mul_pow,Real.sq_sqrt (nn _)] using h

theorem root_mean (p x y z : J → ℝ)
    (nn : ∀ j, 0 ≤ p j) (nz : ∀ j, 0 ≤ z j)
    (per : ∀ j, z j ≤ x j+y j)
    {e η : ℝ} (eq : ∑ j, p j * x j ^ 2 = e) (cost : ∑ j, p j * y j ^ 2 ≤ η) :
    ∑ j, p j * z j ^ 2 ≤ (Real.sqrt e+Real.sqrt η)^2 := by
  have p1 := sum_nonneg (s := univ) (fun j _ => mul_nonneg (nn j) (sq_nonneg (x j)))
  have p2 := sum_nonneg (s := univ) (fun j _ => mul_nonneg (nn j) (sq_nonneg (y j)))
  rw [eq] at p1
  have cs := weighted_cauchy p x y nn
  rw [eq] at cs
  have h := cs.trans (mul_le_mul_of_nonneg_left cost p1)
  have cr : (∑ j, p j * (x j*y j)) ≤ Real.sqrt e*Real.sqrt η := by
    rw [← Real.sqrt_mul p1]
    exact Real.le_sqrt_of_sq_le h
  have m : ∀ j, p j * z j ^ 2 ≤ p j*x j ^ 2 + p j*y j ^ 2 + 2*(p j*(x j*y j)) := by
    intro j
    have q := pow_le_pow_left₀ (nz j) (per j) 2
    linarith [mul_le_mul_of_nonneg_left q (nn j)]
  have t := sum_le_sum (s := univ) (fun j _ => m j)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,eq] at t
  linarith [Real.sq_sqrt p1,Real.sq_sqrt (p2.trans cost)]

theorem dephase_test {a δ e f η : ℝ}
    (flip : f ≤ (Real.sqrt e+Real.sqrt η)^2)
    (cert : a*(1-1/2)-δ ≤ (e+f)/2) :
    a-2*δ ≤ e+(Real.sqrt e+Real.sqrt η)^2 := by linarith

theorem mean_lower {a e δ b n : ℝ} (positive : 0 < n) (hb : 0 ≤ b) (he : 0 ≤ e)
    (bound : a-2*δ ≤ e+(Real.sqrt e+Real.sqrt ((4+4*b)/n))^2) :
    n*(a-2*δ-3*e) ≤ 8*(1+b) := by
  have t : 0 ≤ (4+4*b)/n := by positivity
  have h : a-2*δ-3*e ≤ 2*((4+4*b)/n) := by
    nlinarith [sq_nonneg (Real.sqrt e-Real.sqrt ((4+4*b)/n)),
      Real.sq_sqrt he,Real.sq_sqrt t]
  rw [← mul_div_assoc] at h
  linarith [(le_div_iff₀ positive).mp h]

#print axioms root_cost
#print axioms weighted_cauchy
#print axioms root_mean
#print axioms dephase_test
#print axioms mean_lower
end Sweep



/- Singular-value and operator Schmidt estimates for one untagged
Hamiltonian. All Hilbert-Schmidt sums below are finite. -/
namespace Sweep
open Finset
open scoped InnerProductSpace

theorem pair_commutator (a b : ℂ) (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (x-y)^2*‖a‖^2 ≤ ‖y • b-x • a‖^2+‖x • b-y • a‖^2 := by
  have u : ‖y • b-x • a‖^2+‖x • b-y • a‖^2-(x-y)^2*‖a‖^2=
      (x-y)^2*‖b‖^2+2*x*y*‖a-b‖^2 := by
    simp only [real_sq,Complex.sub_re,Complex.sub_im,Complex.real_smul,Complex.mul_re,
      Complex.mul_im,Complex.ofReal_re,Complex.ofReal_im]
    ring
  have p : 0 ≤ (x-y)^2*‖b‖^2+2*x*y*‖a-b‖^2 := by positivity
  linarith

variable {I J G : Type*} [Fintype I] [Fintype J] [Fintype G]

theorem polar_loss (a b : I → I → ℂ) (d : I → ℝ) (nd : ∀ i, 0 ≤ d i)
    (ha : ∀ i j, a j i=star (a i j)) (hb : ∀ i j, b j i=star (b i j)) :
    (∑ i, ∑ j, (d i-d j)^2*‖a i j‖^2) ≤
       2*∑ i, ∑ j, ‖d j • b i j-d i • a i j‖^2 := by
  have m := sum_le_sum (s := univ) (fun i _ => sum_le_sum (s := univ) (fun j _ =>
    pair_commutator (a i j) (b i j) (d i) (d j) (nd i) (nd j)))
  have sy : ∀ i j, ‖d i • b i j-d j • a i j‖=‖d i • b j i-d j • a j i‖ := by
    intro i j
    rw [ha i j,hb i j,← norm_star (d i • b i j - d j • a i j)]
    simp only [star_sub,star_smul,star_trivial]
  apply m.trans_eq
  simp only [sum_add_distrib]
  rw [two_mul]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro j _
  exact sum_congr rfl (fun i _ => congrArg (·^2) (sy i j))

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem schmidt_loss (x y : J → G → E)
    (unit : ∀ j, ∑ g, ‖x j g‖^2=1) :
    (∑ j, ∑ g, ⟪x j g,y j g⟫_ℝ)^2 ≤
      (Fintype.card J:ℝ)*∑ j, ∑ g, ‖y j g‖^2 := by
  let a := fun v : J × G => x v.1 v.2
  let b := fun v : J × G => y v.1 v.2
  have h : |∑ v, ⟪a v,b v⟫_ℝ| ≤ ∑ v, ‖a v‖*‖b v‖ :=
    (abs_sum_le_sum_abs _ _).trans (sum_le_sum (fun i _ => abs_real_inner_le_norm _ _))
  have c := (pow_le_pow_left₀ (abs_nonneg _) h 2).trans
    (sum_mul_sq_le_sq_mul_sq univ (fun v => ‖a v‖) (fun v => ‖b v‖))
  rw [sq_abs] at c
  simpa only [a,b,Fintype.sum_prod_type,unit,sum_const,card_univ,nsmul_eq_mul,mul_one] using c

theorem rank_drop {d D r s t : ℝ} (hD : 0 < D)
    (size : d ≤ D*r) (trace : t^2 ≤ d*s) (nn : 0 ≤ s) :
    t^2/D ≤ r*s := by
  apply (div_le_iff₀ hD).mpr
  linarith [mul_le_mul_of_nonneg_right size nn]

#print axioms pair_commutator
#print axioms polar_loss
#print axioms schmidt_loss
#print axioms rank_drop
end Sweep



/- The average operator is sampled without requiring an approximation
of any individual addressed row. -/
namespace Sweep
open Finset
variable {J : Type*} [Fintype J]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
open scoped InnerProductSpace

theorem sample_square (x : J → E)
    (bound : ℝ)
    (norm : ∀ i, ‖x i‖^2 ≤ bound)
    (centered : ∀ i j, i ≠ j → ⟪x i,x j⟫_ℝ=0) :
    ‖∑ i, x i‖^2 ≤ Fintype.card J*bound := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  have le : ∀ i, ∑ j, ⟪x i,x j⟫_ℝ ≤ bound := by
    intro i
    rw [sum_eq_single i]
    · rw [real_inner_self_eq_norm_sq]
      exact norm i
    · exact fun j _ h => centered i j (Ne.symm h)
    · simp
  simpa using sum_le_sum (s := univ) (fun i _ => le i)

theorem variance_shift (x v : E) (orth : ⟪x,v⟫_ℝ=0) :
    ‖x+v‖^2=‖x‖^2+‖v‖^2 := by rw [norm_add_sq_real,orth]; ring

theorem sample_width (p cost sites test : J → ℝ)
    (nn : ∀ j, 0 ≤ p j) (normed : ∑ j, p j=1)
    {n r a s w e ε : ℝ} (hn : 0 < n) (ha : 0 ≤ a) (hr : 0 ≤ r) (hs : 0 < s)
    (est : ∀ j, a*(1-sites j/n)-e ≤ test j)
    (charge : ∀ j, (test j)^2 ≤ r*(cost j)/2)
    (width : ∑ j, p j*sites j ≤ s*w)
    (accuracy : ∑ j, p j*cost j ≤ 4*ε^2+1/s) :
    2*max 0 (a*(1-s*w/n)-e)^2 ≤ r*(4*ε^2+1/s) := by
  have lower : a*(1-s*w/n)-e ≤ ∑ j, p j*test j := by
    have step : ∀ j, p j*(a-e)-(a/n)*(p j*sites j) ≤ p j*test j := by
      intro j
      have t := mul_le_mul_of_nonneg_left (est j) (nn j)
      field_simp at t ⊢
      linarith
    have v := sum_le_sum (s := univ) (fun j _ => step j)
    rw [sum_sub_distrib,← sum_mul,normed,← mul_sum] at v
    have e1 := mul_le_mul_of_nonneg_left width (div_nonneg ha hn.le)
    linarith [show a*(1-s*w/n)-e = (a-e)-(a/n)*(s*w) by ring]
  have cs := weighted_cauchy p (fun _ => 1) test nn
  simp only [one_mul,one_pow,mul_one,normed] at cs
  have upper : ∑ j, p j*(test j)^2 ≤ (r/2)*∑ j, p j*cost j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    linarith [mul_le_mul_of_nonneg_left (charge j) (nn j)]
  have h := (cs.trans upper).trans (mul_le_mul_of_nonneg_left accuracy (by positivity))
  rw [max_def]
  split
  · next hp =>
      linarith [pow_le_pow_left₀ hp lower 2]
  · norm_num
    positivity

theorem example_constants {n w : ℝ} (hn : 0 < n)
    (test : 2*max 0 (1/312*(1-2^25*w/n))^2 ≤
      78*(4*(1/16384)^2+1/2^25)) : n/2^26 ≤ w := by
  by_contra! small
  have h : (1:ℝ)/2 > 2^25*w/n := by
    apply (div_lt_iff₀ hn).mpr
    linarith
  have lo : (1:ℝ)/624 ≤ max 0 (1/312*(1-2^25*w/n)) :=
    le_max_of_le_right (by linarith)
  linarith [pow_le_pow_left₀ (by norm_num) lo 2]

#print axioms sample_square
#print axioms variance_shift
#print axioms sample_width
#print axioms example_constants
end Sweep



/- Block sizes and the use of unnormalized prices in the constructive
upper bound on phase cost. -/
namespace Sweep
open Finset

def chunks (n k : ℕ) : ℕ :=
  if k<7 then n else
  let L := 6*((k-1)/6)+2
  n/L + (if n%L < 8 then n%L else 1+(n%L-2)%6)

theorem base_length (k : ℕ) (hk : 7 ≤ k) :
    8 ≤ 6*((k-1)/6)+2 ∧ 6*((k-1)/6)+2 ≤ k+1 ∧
    k+1 ≤ 2*(6*((k-1)/6)+2) := by omega

theorem chunk_bill (n k : ℕ) (hk : k<n) :
    (k+1)*chunks n k ≤ 9*n := by
  unfold chunks
  split
  · next h => exact (Nat.mul_le_mul_right n (by omega : k+1 ≤ 9))
  · next h =>
      let L := 6*((k-1)/6)+2
      let r := if n%L < 8 then n%L else 1+(n%L-2)%6
      have step : k+1 ≤ 2*L := (base_length k (by omega)).2.2
      have tails : r ≤ 7 := by unfold r; split <;> omega
      change (k+1)*(n/L+r) ≤ _
      rw [Nat.mul_add]
      have h1 := Nat.mul_le_mul_right (n/L) step
      have h2 := Nat.mul_le_mul (show k+1 ≤ n from hk) tails
      nlinarith [Nat.div_mul_le_self n L]

theorem stitch (a : ℕ → ℝ) (b : ℕ → ℝ) (k : ℝ) (n : ℕ)
    (coverage : ∀ i < n, k*(b (i+1)-b i) ≤ a i) :
    k*(b n-b 0) ≤ ∑ i ∈ range n, a i := by
  have h := sum_le_sum (s := range n) (fun i hi => coverage i (mem_range.mp hi))
  rwa [← mul_sum,sum_range_sub] at h

theorem gap_order {n b k f : ℝ} (hn : 0 < n) (hb : 0 < b)
    (size : (k+1)*b ≤ 9*n) (linked : 1/312 ≤ b*f) :
    (k+1)/(2808*n) ≤ f := by
  apply (div_le_iff₀ (by positivity)).mpr
  have pos : 0 ≤ f := by
    by_contra! neg
    linarith [mul_neg_of_pos_of_neg hb neg]
  apply le_of_mul_le_mul_right _ hb
  linarith [mul_le_mul_of_nonneg_left linked hn.le]

theorem budget_address_count {q n k : ℕ} (many : 2*n-1 ≤ q*(2+4*k)) :
    n ≤ q*(1+2*k) := by
  rw [show q*(2+4*k)=2*(q*(1+2*k)) by ring] at many
  omega

#print axioms base_length
#print axioms chunk_bill
#print axioms stitch
#print axioms gap_order
#print axioms budget_address_count
end Sweep



/- The integer inequality used on a nonempty sample is false at K=0.
Trace bounds are used for the latter. -/
namespace Sweep
open Finset
theorem number_ratio (K n : ℕ) (pos : 1 ≤ K) (upper : K ≤ n) :
    n ≤ K*2^(n-K) := by
  have le : ∀ m : ℕ, 1+m ≤ 2^m := by
    intro m
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ]
      omega
  have a : K+(n-K)=n := by omega
  calc
    n = K+(n-K) := a.symm
    _ ≤ K*(1+(n-K)) := by nlinarith
    _ ≤ _ := Nat.mul_le_mul_left _ (le _)

theorem height_ratio (K n : ℕ) (pos : 1 ≤ K) (upper : K ≤ n) :
    (2:ℝ)^K/2^n ≤ (K:ℝ)/n := by
  have hn : (0:ℝ)<n := by exact_mod_cast (by omega : 0<n)
  apply (div_le_div_iff₀ (by positivity) hn).mpr
  have a : (n:ℝ) ≤ K*2^(n-K) := by exact_mod_cast number_ratio K n pos upper
  have h := mul_le_mul_of_nonneg_right a (show 0 ≤ (2:ℝ)^K by positivity)
  rw [mul_assoc,← pow_add,Nat.sub_add_cancel upper,mul_comm (n:ℝ)] at h
  exact h

theorem right_trace {a e δ d t : ℝ} (hd : 4 ≤ d)
    (measure : e+(d-1)*(a-δ) ≤ d*t) (pos : 0 ≤ a-δ-e) :
    (3/4)*(a-δ-e) ≤ t-e := by
  have h := mul_nonneg (show 0 ≤ d-4 by linarith) pos
  apply le_of_mul_le_mul_left _ (show 0<d by linarith)
  linarith

theorem empty_support {a e δ d t r c : ℝ} (hd : 4 ≤ d)
    (measure : e+(d-1)*(a-δ) ≤ d*t) (nn : 0 ≤ r*c)
    (estimate : 4*(t-e)^2 ≤ r*c) :
    2*max 0 (a-δ-e)^2 ≤ r*c := by
  rw [max_def]
  split
  · next pos =>
    have h := right_trace hd measure pos
    linarith [pow_le_pow_left₀ (by positivity) h 2,sq_nonneg (a-δ-e)]
  · simpa using nn

#print axioms number_ratio
#print axioms height_ratio
#print axioms right_trace
#print axioms empty_support
end Sweep


