import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/- Supporting checks for the overlapping exterior problem. -/
namespace Overlap699
noncomputable section
open Finset

def q (p : ℝ) := (9+p)/16
def score (p : ℝ) := p*(7*q p + 1)/8

theorem exact_value (p : ℝ) : score p = p*(79+7*p)/128 := by
  unfold score q
  ring


def IsSign (x : ℝ) := x = 1 ∨ x = -1
def star (a b c d : ℝ) :=
  1/2 + (|a+b+c+d| + |a+b-c-d| + |a-b+c-d| + |a-b-c+d|)/32

theorem root_choice (t : ℝ) : max (1/2+t/8) (1/2-t/8) = 1/2+|t|/8 := by
  rcases le_total 0 t with ht | ht
  · rw [abs_of_nonneg ht, max_eq_left (by linarith)]
  · rw [abs_of_nonpos ht, max_eq_right (by linarith)]
    ring

theorem four_patterns {a b c d : ℝ} (ha : IsSign a) (hb : IsSign b)
    (hc : IsSign c) (hd : IsSign d) :
    star a b c d = 5/8+(1-a*b*c*d)/16 := by
  rcases ha with rfl|rfl <;> rcases hb with rfl|rfl <;>
    rcases hc with rfl|rfl <;> rcases hd with rfl|rfl <;> norm_num [star, abs_eq_max_neg]

theorem homogenize {a b c r t : ℝ} (hr : IsSign r) :
    (a*r)*(b*r)*(c*r)*t = -(a*b*c*(-t*r)) := by
  rcases hr with rfl|rfl <;> ring

theorem noisy_graph (p : ℝ) :
    (3/4)*(p*(3/4)+(1-p)*(5/8)) + (1/4)*(1-(p*(3/4)+(1-p)*(5/8))) = q p := by
  unfold q
  ring

theorem orientation {u p : ℝ} (hu : u ≤ p) (hh : 1-u ≤ p) :
    |2*u-1| ≤ 2*p-1 := by
  rw [abs_le]
  constructor <;> linarith

theorem compression {c z b p : ℝ} (hp : 1/2 ≤ p) (hc : |c| ≤ z)
    (hb : |b| ≤ 2*p-1) : (z + b*c)/2 ≤ p*z := by
  have hz : 0 ≤ z := (abs_nonneg _).trans hc
  have hh := calc
    b*c ≤ |b| * |c| := by rw [← abs_mul]; exact le_abs_self _
    _ ≤ (2*p-1)*z := mul_le_mul hb hc (abs_nonneg _) (by linarith)
  linarith

theorem sector_upper {p g h : ℝ} (hg : g ≤ p*q p) (hh : h ≤ p) :
    (7*g+h)/8 ≤ score p := by
  unfold score
  nlinarith

theorem attainment (p : ℝ) :
    (7*q p*((1+(2*p-1))/2) + (1+(2*p-1))/2)/8 = score p := by
  unfold score
  ring

theorem score_mono {p r : ℝ} (hp : 0 ≤ p) (h : p ≤ r) : score p ≤ score r := by
  rw [exact_value,exact_value]
  nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r+p by linarith)]

theorem yes_gap {p : ℝ} (hp : 999/1000 ≤ p) :
    2/3 < (85907007:ℝ)/128000000 ∧ 85907007/128000000 ≤ score p := by
  have h := score_mono (by norm_num) hp
  norm_num [score,q] at h ⊢
  linarith

theorem no_gap {p : ℝ} (hp : 0 ≤ p) (hn : p ≤ 51/100) :
    score p ≤ 421107/1280000 ∧ (421107:ℝ)/1280000 < 1/3 := by
  have h := score_mono hp hn
  norm_num [score,q] at h ⊢
  linarith

def tilt (p : ℝ) := (7*q p*((1+(2*p-1)*(255/257))/2)+p*(256/257))/8

theorem tilt_gap {p : ℝ} (hp : 999/1000 ≤ p) :
    2/3 < (4398452757:ℝ)/6579200000 ∧ 4398452757/6579200000 ≤ tilt p := by
  constructor
  · norm_num
  unfold tilt q
  nlinarith [sq_nonneg (p-999/1000)]

theorem mean_gap {p : ℝ} (hp : 999/1000 ≤ p) :
    1/3 < (7*q p+1)/16 := by unfold q; linarith

theorem bell_required {g w : ℝ} (gmax : g ≤ 5/8) (score_lb : 2/3 ≤ (7*g+w)/8) :
    23/24 ≤ w := by linarith

theorem flag_loss {w b : ℝ} (hw : 23/24 ≤ w) (hb : w ≤ max (256*b/257) (1/257)) :
    23/24 ≤ b := by
  rcases le_max_iff.mp hb with h | h <;> linarith

theorem fidelity_required {w f : ℝ} (hw : 23/24 ≤ w) (hb : w ≤ (1+f)/2) :
    11/12 ≤ f := by linarith

theorem rank_power {m : ℕ} (hm : 0 < m) {R v : ℝ} (hv : 0 ≤ v)
    (hl : (11:ℝ)^(11*m) ≤ v^12) (hu : v ≤ R*6^m) : (3/2:ℝ)^m < R := by
  by_contra! h
  have hv' : v ≤ (9:ℝ)^m := calc
    v ≤ R*6^m := hu
    _ ≤ (3/2:ℝ)^m*6^m := mul_le_mul_of_nonneg_right h (by positivity)
    _ = (9:ℝ)^m := by rw [← mul_pow]; norm_num
  have hc : (11:ℝ)^(11*m) ≤ ((9:ℝ)^12)^m := by
    rw [← pow_mul (9:ℝ), mul_comm 12 m, pow_mul (9:ℝ)]
    exact hl.trans (pow_le_pow_left₀ hv hv' _)
  rw [pow_mul] at hc
  exact (not_lt_of_ge hc) (pow_lt_pow_left₀ (by norm_num) (by norm_num) (Nat.ne_of_gt hm))



/-- Score from a test on one or two exterior basis coordinates. -/
theorem two_columns {d t b c u v : ℝ} (hb : b ≤ t) (hc : c ≤ t)
    (h : d^2 ≤ (t-b)*(t-c)) :
    d*u*v ≤ ((t-b)*u^2 + (t-c)*v^2)/2 := by
  rcases hb.eq_or_lt with he|hlt
  · subst b
    have hd : d = 0 := by nlinarith
    rw [hd]
    nlinarith [mul_nonneg (sub_nonneg.mpr hc) (sq_nonneg v)]
  · apply le_of_mul_le_mul_left _ (sub_pos.mpr hlt)
    nlinarith [sq_nonneg ((t-b)*u-d*v), mul_le_mul_of_nonneg_right h (sq_nonneg v)]

/-- Oriented incidences are charged to both endpoints. The count can
include loops, multiple data directions and zero coefficient entries. -/
theorem charge {ι : Type*} [Fintype ι] (w : ι → ι → ℝ) (s : ι → ℝ)
    (M : ℝ) (hs : ∀ i, 0 ≤ s i) (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i, ∑ j, w i j ≤ M) :
    ∑ i, ∑ j, w i j * ((s i+s j)/2) ≤ M * ∑ i, s i := by
  have eq : (∑ i, ∑ j, w i j * s j) = ∑ i, ∑ j, w i j * s i := by
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    rw [hsym j i]
  have bound : (∑ i, ∑ j, w i j * s i) ≤ M * ∑ i, s i := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    rw [← Finset.sum_mul]
    exact mul_le_mul_of_nonneg_right (hrow i) (hs i)
  have ident : (∑ i, ∑ j, w i j * ((s i+s j)/2)) =
      (∑ i, ∑ j, w i j * s i) / 2 + (∑ i, ∑ j, w i j * s j) / 2 := by
    simp only [div_eq_mul_inv, Finset.sum_mul, ← Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [ident,eq]
  linarith

theorem sparse_cutoff {v a t M : ℝ} (hm : 1 ≤ M) (hflip : v ≤ 2*a)
    (hcharge : v-a ≤ M*(t-a)) : (M+1)*v ≤ 2*M*t := by
  nlinarith [mul_nonneg (sub_nonneg.mpr hm) (sub_nonneg.mpr hflip)]

theorem sparse_yes {v t M : ℝ} (hm : 1 ≤ M) (hy : 2/3 ≤ v)
    (hs : (M+1)*v ≤ 2*M*t) : 1/3+1/(3*M) ≤ t := by
  have hpos : 0 < M := by linarith
  rw [add_comm, ← le_sub_iff_add_le, div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hy (show 0 ≤ M+1 by linarith)]


theorem graph_point {u b p : ℝ} (hub : u ≤ p) (hb : b ≤ q p)
    (hn : 0 ≤ b) (hp : 0 ≤ p) : u*b ≤ p*q p :=
  mul_le_mul hub hb hn hp

theorem flip_payoff (z : ℝ) :
    (3/4)*z+(1/4)*(1-z) = 1/4+z/2 := by ring

theorem graph_average {ι : Type*} [Fintype ι] (w f : ι → ℝ)
    (hw : ∑ i, w i = 1) :
    (∑ i, w i * (1/4+(5/8+f i/8)/2)) = q (∑ i, w i*f i) := by
  have line : ∀ i, w i * (1/4+(5/8+f i/8)/2) = w i*(9/16)+(w i*f i)*(1/16) :=
    fun i => by ring
  simp only [line, Finset.sum_add_distrib, ← Finset.sum_mul, hw]
  unfold q
  ring

theorem two_column_test {ι : Type*} [Fintype ι]
    (b u : ι → ℝ) (w d : ι → ι → ℝ) (t v M : ℝ)
    (hb : ∀ i, b i ≤ t)
    (hd : ∀ i j, d i j ^ 2 ≤ (t-b i)*(t-b j))
    (hw : ∀ i j, 0 ≤ w i j)
    (hsym : ∀ i j, w i j = w j i)
    (hrow : ∀ i, ∑ j, w i j ≤ M)
    (hn : ∑ i, u i ^ 2 = 1)
    (hflip : v ≤ 2 * ∑ i, b i*u i^2)
    (hsum : v - ∑ i, b i*u i^2 ≤ ∑ i, ∑ j, w i j*(d i j*u i*u j))
    (hm : 1 ≤ M) : (M+1)*v ≤ 2*M*t := by
  let s i := (t-b i)*u i^2
  have hs : ∀ i, 0 ≤ s i := fun i => mul_nonneg (sub_nonneg.mpr (hb i)) (sq_nonneg _)
  have heq : ∑ i, s i = t - ∑ i, b i*u i^2 := by
    simp only [s,sub_mul,Finset.sum_sub_distrib,← Finset.mul_sum,hn,mul_one]
  have hc := charge w s M hs hsym hrow
  rw [heq] at hc
  apply sparse_cutoff hm hflip
  apply hsum.trans
  apply le_trans _ hc
  apply Finset.sum_le_sum
  intro i _
  apply Finset.sum_le_sum
  intro j _
  exact mul_le_mul_of_nonneg_left (two_columns (hb i) (hb j) (hd i j)) (hw i j)

theorem full_score_bound {p : ℝ} (hp : 0 ≤ p) (hu : p ≤ 1) :
    score p ≤ 43/64 := by
  have h := score_mono hp hu
  norm_num [exact_value] at h
  rw [exact_value]; exact h

theorem pinned_no {w p : ℝ} (hp : 0 ≤ p) (hn : p ≤ 51/100)
    (hw : w ≤ score p) : w ≤ 421107/1280000 :=
  hw.trans (no_gap hp hn).1

theorem rotated_table :
    (255:ℝ)^2+32^2=257^2 ∧ (16:ℝ)^2+1=257 ∧
    (16:ℝ)^2-1=255 ∧ (2:ℝ)*16=32 := by norm_num

theorem low_rank_gap {g b : ℝ} (hg : g ≤ 5/8) (hb : b ≤ 3/4) :
    (7*g+b)/8 ≤ 41/64 ∧ (41:ℝ)/64 < 2/3 := by
  constructor <;> linarith

#print axioms exact_value
#print axioms root_choice
#print axioms four_patterns
#print axioms homogenize
#print axioms noisy_graph
#print axioms orientation
#print axioms compression
#print axioms sector_upper
#print axioms attainment
#print axioms score_mono
#print axioms yes_gap
#print axioms no_gap
#print axioms tilt_gap
#print axioms mean_gap
#print axioms bell_required
#print axioms flag_loss
#print axioms fidelity_required
#print axioms rank_power
#print axioms two_columns
#print axioms charge
#print axioms sparse_cutoff
#print axioms sparse_yes
#print axioms graph_point
#print axioms flip_payoff
#print axioms graph_average
#print axioms two_column_test
#print axioms full_score_bound
#print axioms pinned_no
#print axioms rotated_table
#print axioms low_rank_gap

end
end Overlap699
