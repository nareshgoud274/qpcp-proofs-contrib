import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Data.Finset.Powerset

/- Original module: Counting -/
section
/- Bounds for the number of r-defect strings. Pairing the forward and
reverse factorial products avoids a real-exponent AM-GM dependency. -/
namespace Band
open Finset

theorem factorial_pair (r : ℕ) :
    2^r * r.factorial ≤ (r+1)^r := by
  have step : ∀ i ∈ range r, 4 * (i+1) * (r-1-i+1) ≤ (r+1)^2 := by
    intro i hi
    have hi' := mem_range.mp hi
    have he : (i+1) + (r-1-i+1) = r+1 := by omega
    rw [← he]
    have pair : ∀ a b : ℕ, 4*a*b ≤ (a+b)^2 := by
      intro a b
      have h : (4:ℤ)*a*b ≤ ((a:ℤ)+b)^2 := by nlinarith [sq_nonneg ((a:ℤ)-b)]
      exact_mod_cast h
    exact pair _ _
  have hh : (∏ i ∈ range r, 4 * (i+1) * (r-1-i+1)) ≤
      ∏ _i ∈ range r, (r+1)^2 :=
    prod_le_prod₀ (fun _ _ => Nat.zero_le _) step
  rw [prod_mul_distrib, prod_mul_distrib, prod_const, card_range,
      prod_const, card_range,
      prod_range_reflect (fun j => j+1) r,
      ← Nat.factorial_eq_prod_range_add_one] at hh
  have hc : (2^r * r.factorial)^2 ≤ ((r+1)^r)^2 := by
    rw [mul_pow, show ((2:ℕ)^r)^2 = 4^r by
      rw [← pow_mul, Nat.mul_comm, pow_mul]; rfl,
      show ((r+1)^r)^2 = ((r+1)^2)^r by rw [← pow_mul, Nat.mul_comm, pow_mul]]
    simpa only [pow_two,mul_assoc] using hh
  by_contra! h
  exact (not_lt.mpr hc) (Nat.pow_lt_pow_left h (by decide))

theorem choose_many (n r : ℕ) (hr : 2 ≤ r) (hn : 16384*r ≤ n) :
    21844^r ≤ n.choose r := by
  have a : (r+1)*21844 ≤ 2*(n+1-r) := by omega
  have b := Nat.pow_le_pow_left a r
  rw [mul_pow, mul_pow] at b
  have step : (2^r * r.factorial)*21844^r ≤ 2^r * (r.factorial * n.choose r) := by
    calc
      _ ≤ (r+1)^r*21844^r := Nat.mul_le_mul_right _ (factorial_pair r)
      _ ≤ _ := b
      _ ≤ _ := by
        rw [← Nat.descFactorial_eq_factorial_mul_choose]
        exact Nat.mul_le_mul_left _ (Nat.pow_sub_le_descFactorial n r)
  rw [← mul_assoc] at step
  exact Nat.le_of_mul_le_mul_left step (Nat.mul_pos (by positivity) (Nat.factorial_pos _))

theorem strict_base : (783:ℝ) < 21844 * (33/100)^2 / 3 := by norm_num

theorem shell_factor (n r : ℕ) (hr : 2 ≤ r) (hn : 16384*r ≤ n) :
    (7929372/10000:ℝ)^r ≤ (n.choose r:ℝ) * (33/100)^(2*r) / 3^r := by
  have h : ((21844:ℝ)^r) ≤ n.choose r := by exact_mod_cast choose_many n r hr hn
  rw [show (7929372/10000:ℝ) = 21844*(33/100)^2/3 by norm_num, div_pow, mul_pow, pow_mul]
  gcongr

#print axioms factorial_pair
#print axioms choose_many
#print axioms strict_base
#print axioms shell_factor
end Band
end

/- Original module: Recurrence -/
section
namespace Band
noncomputable section

/-- Coefficients divided by n choose i.  The index j is the score weight. -/
def Rec (n j : ℕ) (g : ℕ → ℝ) : Prop :=
  g 0 = 1 ∧ (n:ℝ)*g 1 = (n:ℝ)-3*j ∧
  ∀ i : ℕ, 0 < i → i < n →
     ((n:ℝ)-i)*g (i+1) = (n-3*(j:ℝ)+i)*g i - 2*i*g (i-1)

theorem cone_step (n j i x y z a : ℝ) (hi : 0 ≤ i) (hn : i < n) (ha : 0 < a)
    (h : (n-i)*z=(n-3*j+i)*y-2*i*x)
    (bound : 0 ≤ a*(n-3*j+i)-2*i-a^2*(n-i))
    (hy : 0 ≤ y) (hxy : a*x ≤ y) : a*y ≤ z := by
  apply le_of_mul_le_mul_left _ (show 0 < a*(n-i) from mul_pos ha (by linarith))
  have hb := mul_nonneg bound hy
  have hc := mul_nonneg hi (sub_nonneg.mpr hxy)
  have hh := congrArg (fun r : ℝ => a*r) h
  linarith

theorem cone_all (n j k : ℕ) (g : ℕ → ℝ) (a : ℝ)
    (h : Rec n j g) (ha : 0 < a) (hk : k ≤ n)
    (hb : ∀ i : ℕ, i < k → 0 ≤ a*((n:ℝ)-3*j+i)-2*i-a^2*(n-i))
    (i : ℕ) (hi : i < k) : a^i ≤ g i ∧ a*g i ≤ g (i+1) := by
  induction i with
  | zero =>
    have hp : 0 < (n:ℝ) := by exact_mod_cast (show 0 < n by omega)
    have he := hb 0 hi
    simp only [Nat.cast_zero] at he
    constructor
    · rw [pow_zero, h.1]
    · rw [h.1, zero_add]
      apply le_of_mul_le_mul_left _ (mul_pos ha hp)
      have h1 := congrArg (fun r : ℝ => a*r) h.2.1
      linarith
  | succ i ih =>
    obtain ⟨hx,hy⟩ := ih (by omega)
    have h1 : a^(i+1) ≤ g (i+1) := by
      rw [pow_succ']
      exact le_trans (mul_le_mul_of_nonneg_left hx ha.le) hy
    have hn : (↑(i+1:ℕ):ℝ) < n := by exact_mod_cast (show i+1<n by omega)
    have hs := h.2.2 (i+1) (by omega) (by omega)
    rw [Nat.add_sub_cancel] at hs
    exact ⟨h1,cone_step _ _ _ _ _ _ _ (by positivity) hn ha hs (hb _ hi)
      ((pow_nonneg ha.le _).trans h1) hy⟩

theorem cone_last (n j k : ℕ) (g : ℕ → ℝ) (a : ℝ)
    (h : Rec n j g) (ha : 0 < a) (hk : k ≤ n)
    (hb : ∀ i : ℕ, i < k → 0 ≤ a*((n:ℝ)-3*j+i)-2*i-a^2*(n-i)) :
    a^k ≤ g k := by
  cases k with
  | zero => rw [h.1,pow_zero]
  | succ i =>
    obtain ⟨hx,hy⟩ := cone_all n j (i+1) g a h ha hk hb i (by omega)
    rw [pow_succ']
    exact (mul_le_mul_of_nonneg_left hx ha.le).trans hy

theorem defect_lower (n j k : ℕ) (g : ℕ → ℝ)
    (h : Rec n j g) (hj : 9*j ≤ 2*n) (hk : 16384*k ≤ n) :
    (33/100:ℝ)^k ≤ g k := by
  apply cone_last _ _ _ _ _ h (by norm_num) (by omega)
  intro i hi
  have h1 : 9*(j:ℝ) ≤ 2*n := by exact_mod_cast hj
  have h2 : 16384*(i:ℝ) ≤ n := by exact_mod_cast (show 16384*i≤n by omega)
  linarith [show (0:ℝ) ≤ i by positivity]

theorem reversed_lower (n j k : ℕ) (g : ℕ → ℝ)
    (h : Rec n j g) (hj : 16384*j ≤ n) (hk : 9*k ≤ 2*n) :
    (99/100:ℝ)^k ≤ g k := by
  apply cone_last _ _ _ _ _ h (by norm_num) (by omega)
  intro i hi
  have h1 : 16384*(j:ℝ) ≤ n := by exact_mod_cast hj
  have h2 : 9*(i:ℝ) ≤ 2*n := by exact_mod_cast (show 9*i≤2*n by omega)
  linarith [show (0:ℝ) ≤ i by positivity]

#print axioms cone_step
#print axioms cone_all
#print axioms cone_last
#print axioms defect_lower
#print axioms reversed_lower
end
end Band
end

/- Original module: Shell -/
section
namespace Band
open Finset
noncomputable section

def sepTerm (n r j : ℕ) : ℝ :=
  ((n-r).choose j:ℝ) * 2^(n-r-j) / 3^(n-r)

def trialTerm (n r j : ℕ) (x : ℝ) : ℝ :=
  ((n.choose j:ℝ) * 2^(n-j) / 3^n) * (n.choose r * x^2 / 2^r)

theorem compare_weight (n r j : ℕ) (h : r+j ≤ n) (x : ℝ) :
    sepTerm n r j * ((n.choose r:ℝ) * x^2 / 3^r) ≤ trialTerm n r j x := by
  have h1 : ((n-r).choose j:ℝ) ≤ n.choose j := by
    exact_mod_cast Nat.choose_le_choose j (Nat.sub_le n r)
  have h2 : (3:ℝ)^n = 3^(n-r) * 3^r := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
  have h3 : (2:ℝ)^(n-j) = 2^(n-r-j) * 2^r := by
    rw [← pow_add, show n-r-j+r=n-j by omega]
  unfold sepTerm trialTerm
  rw [h2,h3]
  calc
    _ ≤ ((n.choose j:ℝ) * 2^(n-r-j) / 3^(n-r)) * ((n.choose r:ℝ) * x^2 / 3^r) := by
      exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right h1 (by positivity)) (by positivity)) (by positivity)
    _ = _ := by field_simp

theorem compare_shell (n r j : ℕ) (g : ℕ → ℝ)
    (rec' : Rec n j g) (hr : 2 ≤ r) (hn : 16384*r ≤ n) (hj : 9*j ≤ 2*n) :
    sepTerm n r j * (7929372/10000:ℝ)^r ≤ trialTerm n r j (g r) := by
  have hb := defect_lower n j r g rec' hj hn
  apply le_trans _ (compare_weight n r j (by omega) (g r))
  have hpos : 0 ≤ sepTerm n r j := by unfold sepTerm; positivity
  apply mul_le_mul_of_nonneg_left _ hpos
  apply le_trans (shell_factor n r hr hn)
  rw [Nat.mul_comm 2 r, pow_mul]
  gcongr

theorem compare_sum (n r l : ℕ) (g : ℕ → ℕ → ℝ)
    (hr : 2 ≤ r) (hn : 16384*r ≤ n) (hl : 9*l ≤ 2*n)
    (hrec : ∀ j, j ≤ l → Rec n j (g j)) :
    (∑ j ∈ range (l+1), sepTerm n r j) * (7929372/10000:ℝ)^r ≤
      ∑ j ∈ range (l+1), trialTerm n r j (g j r) := by
  rw [sum_mul]
  refine sum_le_sum fun j hj => ?_
  have hj' := mem_range.mp hj
  exact compare_shell n r j (g j) (hrec j (by omega)) hr hn (by omega)

theorem one_defect (n j : ℝ) (hn : 0 < n) (hs : 9*j ≤ 2*n) :
    n/21 ≤ (n-3*j)^2/(3*(n-j)) := by
  rw [le_div_iff₀ (by linarith)]
  nlinarith [mul_nonneg (show 0 ≤ 2*n-9*j by linarith) (show 0 ≤ n-7*j/3 by linarith)]

#print axioms compare_weight
#print axioms compare_shell
#print axioms compare_sum
#print axioms one_defect
end
end Band
end

/- Original module: Polynomial -/
section
/- The signed coefficient formula follows from a differential identity.
We work with real coefficients. All algebra here is exact. -/
namespace Band
open Polynomial Finset
noncomputable section

def gen (n j : ℕ) : ℝ[X] := (1+X)^(n-j) * (1-2*X)^j
def normCoeff (n j i : ℕ) : ℝ := (gen n j).coeff i / n.choose i

theorem d_power (p : ℝ[X]) (a : ℕ) :
    p * derivative (p^a) = C (a:ℝ) * p^a * derivative p := by
  cases a with
  | zero => simp
  | succ i =>
    rw [derivative_pow,Nat.add_sub_cancel,pow_succ]
    ring

theorem gen_diff (n j : ℕ) (h : j ≤ n) :
    let p := gen n j
    derivative p - X * derivative p - C 2 * (X * (X * derivative p)) =
      C ((n:ℝ)-3*j) * p - C (2*(n:ℝ)) * (X*p) := by
  let a : ℝ[X] := 1+X
  let b : ℝ[X] := 1-2*X
  have ha : derivative a = 1 := by simp [a]
  have hb : derivative b = -2 := by simp [b]
  have e : a*b*derivative (gen n j) =
      (b*C ((n:ℝ)-j)-a*C (j:ℝ)*2)*gen n j := by
    change a*b*derivative (a^(n-j)*b^j) = _ * (a^(n-j)*b^j)
    rw [derivative_mul]
    calc
      _ = b*b^j*(a*derivative (a^(n-j))) + a*a^(n-j)*(b*derivative (b^j)) := by ring
      _ = _ := by rw [d_power,d_power,ha,hb,Nat.cast_sub h]; ring
  dsimp only
  dsimp only [a,b] at e
  simp only [map_sub,map_mul,map_ofNat] at e ⊢
  linear_combination e

theorem coeff_euler (p : ℝ[X]) (k : ℕ) :
    (X * derivative p).coeff k = (k:ℝ) * p.coeff k := by
  cases k with
  | zero => simp
  | succ i => rw [coeff_X_mul, coeff_derivative, Nat.cast_succ, mul_comm]

theorem gen_zero (n j : ℕ) : (gen n j).coeff 0 = 1 := by
  rw [coeff_zero_eq_eval_zero]
  simp [gen]

theorem gen_one (n j : ℕ) (h : j ≤ n) : (gen n j).coeff 1 = (n:ℝ)-3*j := by
  have he := congrArg (fun p : ℝ[X] => p.coeff 0) (gen_diff n j h)
  simp only [coeff_sub,coeff_derivative,coeff_C_mul,coeff_X_mul_zero,gen_zero] at he
  simpa using he

theorem gen_recur (n j i : ℕ) (hj : j ≤ n) (hi : 0 < i) :
    ((i:ℝ)+1)*(gen n j).coeff (i+1) =
      (n-3*(j:ℝ)+i)*(gen n j).coeff i -
      2*(n-(i:ℝ)+1)*(gen n j).coeff (i-1) := by
  have h := congrArg (fun p : ℝ[X] => p.coeff i) (gen_diff n j hj)
  cases i with
  | zero => omega
  | succ k =>
    simp only [coeff_sub,coeff_C_mul,coeff_derivative,coeff_X_mul,Nat.cast_succ,
      Nat.add_sub_cancel] at h ⊢
    rw [coeff_euler] at h
    linarith

theorem recover (n j i : ℕ) (hi : i ≤ n) :
    (gen n j).coeff i = n.choose i * normCoeff n j i := by
  have hn : (n.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  exact (mul_div_cancel₀ _ hn).symm

theorem adjacent (n i : ℕ) (hi : i ≤ n) :
    (n.choose (i+1):ℝ) * (i+1) = n.choose i * ((n:ℝ)-i) := by
  have h := congrArg (fun a : ℕ => (a:ℝ)) (Nat.choose_succ_right_eq n i)
  simpa [Nat.cast_sub hi] using h

theorem normalized_rec (n j : ℕ) (hj : j ≤ n) (hn : 0 < n) :
    Rec n j (normCoeff n j) := by
  refine ⟨?_,?_,?_⟩
  · simp [normCoeff,gen_zero]
  · have h : (n:ℝ) ≠ 0 := by positivity
    simp [normCoeff,gen_one n j hj,mul_div_cancel₀ _ h]
  intro i hi hin
  have hr := gen_recur n j i hj hi
  rw [recover n j (i+1) hin, recover n j i hin.le, recover n j (i-1) (by omega)] at hr
  have a := adjacent n i hin.le
  have b := adjacent n (i-1) (by omega)
  rw [Nat.sub_add_cancel hi, Nat.cast_sub hi, Nat.cast_one, sub_add_cancel,
    sub_sub_eq_add_sub] at b
  apply mul_left_cancel₀ (show (n.choose i:ℝ) ≠ 0 by exact_mod_cast (Nat.choose_pos hin.le).ne')
  linear_combination hr - normCoeff n j (i+1) * a + 2 * normCoeff n j (i-1) * b

theorem concrete_sum (n r l : ℕ) (hr : 2 ≤ r) (hn : 16384*r ≤ n) (hl : 9*l ≤ 2*n) :
    (∑ j ∈ range (l+1), sepTerm n r j) * (7929372/10000:ℝ)^r ≤
      ∑ j ∈ range (l+1), trialTerm n r j (normCoeff n j r) :=
  compare_sum n r l (normCoeff n) hr hn hl (fun j _ => normalized_rec n j (by omega) (by omega))

#print axioms d_power
#print axioms gen_diff
#print axioms coeff_euler
#print axioms gen_zero
#print axioms gen_one
#print axioms gen_recur
#print axioms recover
#print axioms adjacent
#print axioms normalized_rec
#print axioms concrete_sum
end
end Band
end

/- Original module: Words -/
section
namespace Band
open Polynomial Finset
noncomputable section
variable {ι : Type*} [DecidableEq ι]

def signAt (J : Finset ι) (x : ι) : ℝ := if x ∈ J then -2 else 1

theorem gen_product (S J : Finset ι) (h : J ⊆ S) :
    gen S.card J.card = ∏ x ∈ S, (1 + C (signAt J x)*X) := by
  rw [← prod_sdiff (f := fun x => (1 + C (signAt J x)*X : ℝ[X])) h]
  have hx : (∏ x ∈ S \ J, (1+C (signAt J x)*X : ℝ[X])) =
      ∏ _ ∈ S \ J, (1+X : ℝ[X]) := by
    apply prod_congr rfl
    intro x hx
    simp [signAt,(mem_sdiff.mp hx).2]
  have hy : (∏ x ∈ J, (1+C (signAt J x)*X : ℝ[X])) =
      ∏ _ ∈ J, (1-2*X : ℝ[X]) := by
    apply prod_congr rfl
    intro x hx
    simp [signAt,hx,sub_eq_add_neg,map_ofNat]
  rw [hx,hy,prod_const,prod_const,card_sdiff_of_subset h]
  rfl

theorem sign_product (S J : Finset ι) :
    ∏ x ∈ S, signAt J x = (-2:ℝ)^(S ∩ J).card := by
  unfold signAt
  rw [← prod_filter (fun x => x ∈ J) (fun _ => (-2:ℝ)),filter_mem_eq_inter,prod_const]

theorem gen_expand (S J : Finset ι) (h : J ⊆ S) :
    gen S.card J.card = ∑ U ∈ S.powerset,
      C ((-2:ℝ)^(U ∩ J).card) * X^U.card := by
  rw [gen_product S J h, prod_one_add]
  apply sum_congr rfl
  intro U _
  rw [prod_mul_distrib,prod_const,← map_prod,sign_product]

theorem coeff_finite {α : Type*} (s : Finset α) (f : α → ℝ[X]) (i : ℕ) :
    (∑ x ∈ s, f x).coeff i = ∑ x ∈ s, (f x).coeff i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx,sum_insert hx,coeff_add,ih]

theorem signed_amplitude (S J : Finset ι) (h : J ⊆ S) (i : ℕ) :
    (gen S.card J.card).coeff i = ∑ U ∈ S.powersetCard i, (-2:ℝ)^(U∩J).card := by
  rw [gen_expand S J h,coeff_finite,powersetCard_eq_filter,sum_filter]
  refine sum_congr rfl fun U _ => ?_
  simp only [coeff_C_mul_X_pow,eq_comm (a:=i)]

def wordMass (S J : Finset ι) (i : ℕ) : ℝ :=
  2^(S.card-J.card) / 3^S.card *
    ((∑ U ∈ S.powersetCard i, (-2:ℝ)^(U∩J).card)^2 / (2^i * (S.card.choose i:ℝ)))

theorem word_sum (S : Finset ι) (i j : ℕ) (hi : i ≤ S.card) :
    (∑ J ∈ S.powersetCard j, wordMass S J i) =
       trialTerm S.card i j (normCoeff S.card j i) := by
  have hpos : (S.card.choose i:ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hi).ne'
  let W := (2:ℝ)^(S.card-j) / 3^S.card *
       ((gen S.card j).coeff i ^ 2 / (2^i * (S.card.choose i:ℝ)))
  have hc : (∑ J ∈ S.powersetCard j, wordMass S J i) = ∑ _ ∈ S.powersetCard j, W := by
    apply sum_congr rfl
    intro J hJ
    obtain ⟨hs,hj⟩ := mem_powersetCard.mp hJ
    unfold wordMass W
    rw [← signed_amplitude S J hs, hj]
  rw [hc,sum_const,card_powersetCard,nsmul_eq_mul]
  unfold W trialTerm normCoeff
  field_simp

theorem summed_words (S : Finset ι) (r l : ℕ) (hr : 2 ≤ r)
    (hn : 16384*r ≤ S.card) (hl : 9*l ≤ 2*S.card) :
    (∑ j ∈ range (l+1), sepTerm S.card r j) * (7929372/10000:ℝ)^r ≤
      ∑ j ∈ range (l+1), ∑ J ∈ S.powersetCard j, wordMass S J r := by
  simp_rw [word_sum S r _ (by omega)]
  exact concrete_sum S.card r l hr hn hl

#print axioms gen_product
#print axioms sign_product
#print axioms gen_expand
#print axioms coeff_finite
#print axioms signed_amplitude
#print axioms word_sum
#print axioms summed_words
end
end Band
end

/- Original module: Moments -/
section
/- Telescoping a shifted weight. No binomial division is needed. -/
namespace Band
noncomputable section
open Finset

def mass (w : ℕ → ℝ) (h : ℕ) := ∑ j ∈ range (h+1), w j
def dev (n : ℝ) (j : ℕ) := n - 3*j
def edge (n : ℝ) (w : ℕ → ℝ) (j : ℕ) := (n-j)*w j

def WeightLaw (n : ℝ) (w : ℕ → ℝ) (h : ℕ) :=
  ∀ j : ℕ, j<h → 2*((j:ℝ)+1)*w (j+1) = edge n w j

theorem first (n : ℝ) (w : ℕ → ℝ) (h : ℕ) (hw : WeightLaw n w h) :
    ∑ j ∈ range (h+1), dev n j * w j = edge n w h := by
  induction h with
  | zero => simp [dev,edge]
  | succ h ih =>
    rw [sum_range_succ, ih (fun j hj => hw j (by omega))]
    have ht := hw h (by omega)
    unfold dev edge at *
    rw [Nat.cast_succ]
    linarith

theorem second (n : ℝ) (w : ℕ → ℝ) (h : ℕ) (hw : WeightLaw n w h) :
    ∑ j ∈ range (h+1), (dev n j)^2 * w j =
      2*n*mass w h + (dev n h - 2)*edge n w h := by
  induction h with
  | zero => simp [mass,edge,dev]; ring
  | succ h ih =>
    rw [sum_range_succ, ih (fun j hj => hw j (by omega))]
    have ht := hw h (by omega)
    have hm : mass w (h+1) = mass w h + w (h+1) := by
      unfold mass
      rw [sum_range_succ]
    rw [hm,← ht]
    unfold edge dev
    rw [Nat.cast_succ]
    ring

theorem binomial_law (n h : ℕ) (hh : h ≤ n) :
    WeightLaw n (fun j => (n.choose j:ℝ) * 2^(n-j)) h := by
  intro j hj
  unfold edge
  have hpow : (2:ℝ)^(n-j) = (2:ℝ)^(n-(j+1))*2 := by
    rw [← pow_succ,show n-(j+1)+1 = n-j by omega]
  dsimp only
  rw [hpow]
  linear_combination 2 * (2:ℝ)^(n-(j+1)) * adjacent n j (by omega)

theorem trace_identity (n : ℝ) (w : ℕ → ℝ) (h : ℕ) (hw : WeightLaw n w h) :
    ∑ j ∈ range (h+1), (n+3*(j:ℝ)) * w j =
       2*n*mass w h - edge n w h := by
  rw [← first n w h hw]
  unfold mass
  rw [mul_sum,← sum_sub_distrib]
  refine sum_congr rfl fun j _ => ?_
  unfold dev
  ring

theorem sep_boundary (n : ℕ) (h : ℕ) (hh : h<n) :
    let w := fun j => (n.choose j:ℝ) * 2^(n-j)
    2*(n:ℝ)*(3*mass (fun j => ((n-1).choose j:ℝ)*2^(n-1-j)) h) =
        2*n*mass w h + edge n w h := by
  let w := fun j => (n.choose j:ℝ) * 2^(n-j)
  have law : WeightLaw n w h := binomial_law n h hh.le
  have id := first n w h law
  dsimp only
  rw [← id]
  unfold mass
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun j hj => ?_
  have je := mem_range.mp hj
  have hp := Nat.choose_mul_succ_eq (n-1) j
  rw [Nat.sub_add_cancel (by omega : 1 ≤ n)] at hp
  have hz : ((n-1).choose j:ℝ)*n=n.choose j*((n:ℝ)-j) := by
    rw [← Nat.cast_sub (by omega : j≤n)]
    exact_mod_cast hp
  have he : (2:ℝ)^(n-j) = (2:ℝ)^(n-1-j)*2 := by
    rw [← pow_succ,show n-1-j+1=n-j by omega]
  unfold w dev
  rw [he]
  linear_combination 6*(2:ℝ)^(n-1-j) * hz

#print axioms first
#print axioms second
#print axioms binomial_law
#print axioms trace_identity
#print axioms sep_boundary
end
end Band
end

/- Original module: Jump -/
section
/- A real symmetric 2-by-2 compression. The same real inequality applies
to both parts of a complex vector separately. -/
namespace Band
noncomputable section
def quadratic (c b t x y : ℝ) := x^2+y^2+t*(2*b*x*y+c*y^2)

theorem eigen_bound (c b t r x y : ℝ) (ht : 0 ≤ t) (hr : 0 < r)
    (he : r^2 = c*r+b^2) :
    quadratic c b t x y ≤ (1+t*r)*(x^2+y^2) := by
  unfold quadratic
  apply le_of_mul_le_mul_left _ hr
  have hz := mul_nonneg ht (sq_nonneg (r*x-b*y))
  have hw := congrArg (fun s => t*y^2*s) he
  linarith

theorem eigen_attained (c b t r : ℝ) (he : r^2 = c*r+b^2) :
    quadratic c b t b r = (1+t*r)*(b^2+r^2) := by
  unfold quadratic
  linear_combination -t*r*he

theorem ratio_inc (a b r : ℝ) (ha : 0 ≤ a) (hab : a ≤ b) (hr : 1 ≤ r) :
    (1+a*r)/(1+a) ≤ (1+b*r)/(1+b) := by
  have hb := ha.trans hab
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  nlinarith

/-- Bounds for the positive root, from its equation alone. -/
theorem jump_root (r : ℝ) (hr : 0 < r) (he : r^2 = 5462*r+32768) :
    546799269271951107998/10^17 < r ∧ r < 546799269271951108000/10^17 := by
  have hl : 5462 ≤ r := by nlinarith
  constructor
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r-5462 by linarith)]
  · by_contra! h
    nlinarith [mul_nonneg (sub_nonneg.mpr h) (show 0 ≤ r-5462 by linarith)]

/-- Here t is the boundary weight divided by 2*n times the cumulative
weight. The Python calculations supply the hypothesis on t independently. -/
theorem jump_bracket (r t : ℝ) (hr : 0 < r) (he : r^2 = 5462*r+32768)
    (ht : 16686973918315509623/10^20 < t ∧ t < 16686973918315509624/10^20) :
    (913442514489502/10^12 < 1+t*r ∧ 1+t*r < 913442514489503/10^12) ∧
    (782814468330407/10^12 < (1+t*r)/(1+t) ∧
     (1+t*r)/(1+t) < 782814468330408/10^12) := by
  obtain ⟨ha,hb⟩ := jump_root r hr he
  obtain ⟨hu,hv⟩ := ht
  have hp : 0 < 1+t := by linarith
  have h1 := mul_pos (sub_pos.mpr ha) (show 0 < t by linarith)
  have h2 := mul_pos (sub_pos.mpr hb) (show 0 < t by linarith)
  rw [lt_div_iff₀ hp,div_lt_iff₀ hp]
  constructor <;> constructor <;> linarith

#print axioms eigen_bound
#print axioms eigen_attained
#print axioms ratio_inc
#print axioms jump_root
#print axioms jump_bracket
end
end Band
end
