import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.DotProduct
import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.Real.Sqrt

/- Original module: Repair -/
section
/-!
A finite scalar proof of the rounding step for Discussion 446.
A piece of price a has cost N*a times its conditional minimum. Thus a
piece costs between 0 and 1. An edge costs 3 in these units.
The hypotheses do not assert any circuit simulation or graph theorem.
-/
namespace Repair
open Finset
noncomputable section

def Attains {X : Type} (f : X → ℝ) (m : ℝ) : Prop :=
  (∀ x, m ≤ f x) ∧ (∃ x, f x = m)

/-- A shared choice achieving every local lower bound makes the
minimum of the sum agree with that after making private choices. -/
theorem private_min {P W : Type} [Fintype P] (f : P → W → ℝ)
    (lo : P → ℝ) (w : W)
    (lower : ∀ i u, lo i ≤ f i u)
    (joint : ∀ i, f i w = lo i) :
    Attains (fun u => ∑ i, f i u) (∑ i, lo i) ∧
    Attains (fun u : P → W => ∑ i, f i (u i)) (∑ i, lo i) := by
  constructor
  · exact ⟨fun u => sum_le_sum (fun i _ => lower i u),
      w, sum_congr rfl (fun i _ => joint i)⟩
  · exact ⟨fun u => sum_le_sum (fun i _ => lower i (u i)),
      fun _ => w, sum_congr rfl (fun i _ => joint i)⟩

/-- A common minimizer on positive terms is also necessary for equality
when the shared minimum is attained. -/
theorem joint_necessary {P W : Type} [Fintype P] (f : P → W → ℝ)
    (lo : P → ℝ) (w : W) (lower : ∀ i u, lo i ≤ f i u)
    (eq : ∑ i, f i w = ∑ i, lo i) (j : P) : f j w = lo j := by
  have h : f j w - lo j ≤ ∑ i, (f i w - lo i) :=
    single_le_sum (f := fun i => f i w - lo i)
      (fun i _ => sub_nonneg.mpr (lower i w)) (mem_univ j)
  rw [sum_sub_distrib, eq, sub_self] at h
  exact le_antisymm (sub_nonpos.mp h) (lower j w)

/-- Algebraic consequence of the cited spectral bound, with no
absolute-value assumption on the bottom eigenvalue. -/
theorem boundary (lam h var edges : ℝ) (hs : lam^2 ≤ 50)
    (hh : 0 ≤ h) (hv : h/2 ≤ var)
    (lap : (8 - lam) * var ≤ edges) :
    4*h ≤ 9*edges ∧ h ≤ 3*edges := by
  have hl : 8/9 ≤ 8 - lam := by nlinarith [sq_nonneg (lam - 64/9)]
  have hv0 : 0 ≤ var := by linarith
  have b := mul_le_mul_of_nonneg_right hl hv0
  constructor <;> linarith

/-- The per-piece discrepancy is zero unless a bit has changed.
Debiting every changed incidence is allowed, even if several affect one piece. -/
theorem piece_bound {C : Type} [Fintype C] (a b : ℝ) (debit : C → ℝ)
    (ha : a ≤ 1) (hb : 0 ≤ b) (nonneg : ∀ j, 0 ≤ debit j)
    (changed : a ≠ b → ∃ j, 1 ≤ debit j) : a ≤ b + ∑ j, debit j := by
  by_cases eq : a = b
  · have h : 0 ≤ ∑ j, debit j := sum_nonneg (fun j _ => nonneg j)
    linarith
  · obtain ⟨j, hj⟩ := changed eq
    have he : debit j ≤ ∑ l, debit l :=
      single_le_sum (f := debit) (fun l _ => nonneg l) (mem_univ j)
    linarith

/-- Exact equality of the old block minimum and the minimum after
rounding and edge penalties, before dividing by the fixed normalization. -/
theorem rounding {X Y P C : Type} [Fintype P] [Fintype C]
    (old : X → P → ℝ) (new : Y → P → ℝ)
    (vote : Y → X) (copy : X → Y) (loss : Y → P → C → ℝ)
    (cut : Y → C → ℝ) (m : ℝ)
    (best : Attains (fun x => ∑ i, old x i) m)
    (paid : ∀ y j, ∑ i, loss y i j ≤ 3 * cut y j)
    (step : ∀ y i, old (vote y) i ≤ new y i + ∑ j, loss y i j)
    (same : ∀ x i, new (copy x) i = old x i)
    (zero : ∀ x j, cut (copy x) j = 0) :
    Attains (fun y => (∑ i, new y i) + 3 * ∑ j, cut y j) m := by
  constructor
  · intro y
    have h := sum_le_sum (s := univ) (fun i _ => step y i)
    rw [sum_add_distrib, sum_comm (f := loss y)] at h
    have g := sum_le_sum (s := univ) (fun j _ => paid y j)
    rw [← mul_sum] at g
    exact (best.1 (vote y)).trans (h.trans (add_le_add le_rfl g))
  · obtain ⟨x, hx⟩ := best.2
    refine ⟨copy x, ?_⟩
    simp [same, zero, hx]

theorem normalized {X : Type} (f : X → ℝ) (m B : ℝ)
    (h : Attains f m) (hb : 0 < B) :
    Attains (fun x => f x / B) (m / B) := by
  obtain ⟨x, hx⟩ := h.2
  exact ⟨fun y => div_le_div_of_nonneg_right (h.1 y) hb.le, x, congrArg (fun z => z / B) hx⟩

/-- Unscaled declared incidences, including edge multiplicity. -/
theorem incidence (pairs edges w : ℝ)
    (hp : pairs ≤ 1) (he : edges ≤ 8)
    (hw : w ≤ pairs + 3*edges) :
    pairs + edges ≤ 9 ∧ w ≤ 25 := by
  constructor <;> linarith

theorem scaled_weight (N k m w : ℝ) (hk : 0 ≤ k)
    (hm : m ≤ (2+32*k)*N) (hw : w*(N*(1+96*k)) ≤ 25) (h0 : 0 ≤ w) :
    m*w ≤ 25*(2+32*k)/(1+96*k) := by
  have hb : 0 < 1+96*k := by linarith
  apply (le_div_iff₀ hb).2
  calc
    _ ≤ ((2+32*k)*N*w)*(1+96*k) :=
       mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm h0) hb.le
    _ = (2+32*k)*(w*(N*(1+96*k))) := by ring
    _ ≤ (2+32*k)*25 := mul_le_mul_of_nonneg_left hw (by linarith)
    _ = _ := mul_comm _ _

/-- Lower bound on the number of prices, using the actual residual rule. -/
theorem residual (R : ℕ) (h : 2 ≤ R) :
    R - (R+2)/3 = 2*R/3 ∧ R ≤ 3*(2*R/3) := by omega

theorem length_bound (r : ℕ → ℕ) (t : ℕ)
    (next : ∀ i, i < t → r i ≤ 3 * r (i+1)) :
    r 0 ≤ 3^t * r t := by
  induction t with
  | zero => simp
  | succ t ih =>
    have h := ih (fun i hi => next i (by omega))
    calc
      _ ≤ 3^t * r t := h
      _ ≤ 3^t * (3*r (t+1)) := Nat.mul_le_mul_left _ (next t (by omega))
      _ = _ := by rw [pow_succ, Nat.mul_assoc]

end
end Repair
#print axioms Repair.private_min
#print axioms Repair.joint_necessary
#print axioms Repair.boundary
#print axioms Repair.piece_bound
#print axioms Repair.rounding
#print axioms Repair.normalized
#print axioms Repair.incidence
#print axioms Repair.scaled_weight
#print axioms Repair.residual
#print axioms Repair.length_bound
end

/- Original module: Menu -/
section
/-! The realified option in #397 has real symmetric J, with J² = d² I.
This proof uses only these properties, J ≠ dI, and 0 < d ≤ v. -/
open Matrix Finset
namespace SharedMenu
noncomputable section

variable {V : Type} [Fintype V]

def mass (x : V → ℝ) := x ⬝ᵥ x

theorem nonnegative (x : V → ℝ) : 0 ≤ mass x := by
  exact sum_nonneg (fun i _ => mul_self_nonneg (x i))

theorem positive {x : V → ℝ} (h : x ≠ 0) : 0 < mass x :=
  lt_of_le_of_ne (nonnegative x) (fun h' => h (dotProduct_self_eq_zero.mp h'.symm))

variable [DecidableEq V]

def P (J : Matrix V V ℝ) (v : ℝ) : Matrix V V ℝ :=
  (1/2 : ℝ) • (1 + v⁻¹ • J)

def low (d v : ℝ) : ℝ := (1-d/v)/2

theorem witness (J : Matrix V V ℝ) (d : ℝ)
    (sq : J*J = d^2 • (1 : Matrix V V ℝ))
    (nontriv : J ≠ d • (1 : Matrix V V ℝ)) :
    ∃ x, x ≠ 0 ∧ J *ᵥ x = (-d) • x := by
  have ne : ∃ u, J *ᵥ u ≠ d • u := by
    by_contra! h
    apply nontriv
    apply Matrix.mulVec_injective
    funext u
    rw [smul_mulVec, one_mulVec, h]
  obtain ⟨u, hu⟩ := ne
  refine ⟨J *ᵥ u - d • u, sub_ne_zero.mpr hu, ?_⟩
  rw [mulVec_sub, mulVec_mulVec, sq, smul_mulVec, one_mulVec, mulVec_smul]
  ext i
  simp only [Pi.sub_apply, Pi.smul_apply, smul_eq_mul]
  ring

theorem square (J : Matrix V V ℝ) (d : ℝ)
    (symm : Jᵀ = J) (sq : J*J = d^2 • (1 : Matrix V V ℝ))
    (x : V → ℝ) :
    mass (J *ᵥ x + d • x) = 2*d*((x ⬝ᵥ J *ᵥ x) + d*mass x) := by
  have hx : (J *ᵥ x) ⬝ᵥ (J *ᵥ x) = d^2 * mass x := by
    calc
      _ = (x ᵥ* J) ⬝ᵥ (J *ᵥ x) := by rw [← mulVec_transpose, symm]
      _ = _ := by
        rw [← dotProduct_mulVec, mulVec_mulVec, sq, smul_mulVec,
          one_mulVec, dotProduct_smul]
        rfl
  unfold mass
  rw [add_dotProduct, dotProduct_add, dotProduct_add, hx,
    dotProduct_smul, smul_dotProduct, smul_dotProduct, dotProduct_smul,
    dotProduct_comm (J *ᵥ x) x]
  simp only [mass, smul_eq_mul]
  ring

theorem matrix_form (J : Matrix V V ℝ) (v : ℝ) (x : V → ℝ) :
    x ⬝ᵥ (P J v *ᵥ x) = (mass x + (x ⬝ᵥ J *ᵥ x)/v)/2 := by
  rw [P, smul_mulVec, add_mulVec, one_mulVec, smul_mulVec, dotProduct_smul,
     dotProduct_add, dotProduct_smul]
  simp only [mass,smul_eq_mul,div_eq_mul_inv]
  ring

theorem floor (J : Matrix V V ℝ) (d v : ℝ) (hd : 0 < d) (hv : 0 < v)
    (symm : Jᵀ = J) (sq : J*J = d^2 • (1 : Matrix V V ℝ))
    (x : V → ℝ) :
    low d v * mass x ≤ x ⬝ᵥ (P J v *ᵥ x) := by
  have h := nonnegative (J *ᵥ x + d • x)
  rw [square J d symm sq] at h
  have h' := nonneg_of_mul_nonneg_right h (by linarith : 0 < 2*d)
  rw [low, matrix_form]
  field_simp
  linarith

/-- A rest register of any size can be sliced in a fixed basis. -/
theorem slices {W : Type} [Fintype W] (J : Matrix V V ℝ)
    (d v : ℝ) (hd : 0 < d) (hv : 0 < v)
    (symm : Jᵀ = J) (sq : J*J = d^2 • (1 : Matrix V V ℝ))
    (x : W → V → ℝ) (norm : ∑ j, mass (x j) = 1) :
    low d v ≤ ∑ j, (x j ⬝ᵥ (P J v *ᵥ x j)) := by
  have h := sum_le_sum (s := univ) (fun j _ => floor J d v hd hv symm sq (x j))
  rw [← mul_sum, norm, mul_one] at h
  exact h

/-- All nonnegative combinations of 0, I and P share this optimizer. -/
theorem common (J : Matrix V V ℝ) (d v : ℝ) (hd : 0 < d) (hv : 0 < v)
    (symm : Jᵀ = J) (sq : J*J = d^2 • (1 : Matrix V V ℝ))
    (nontriv : J ≠ d • (1 : Matrix V V ℝ)) :
    ∃ x, x ≠ 0 ∧ ∀ a b : ℝ, 0 ≤ b →
      a + b*((x ⬝ᵥ (P J v *ᵥ x))/mass x) = a + b*low d v ∧
      ∀ y : V → ℝ, y ≠ 0 →
        a + b*low d v ≤ a + b*((y ⬝ᵥ (P J v *ᵥ y))/mass y) := by
  obtain ⟨x,hx,he⟩ := witness J d sq nontriv
  refine ⟨x,hx,?_⟩
  intro a b hb
  have hmass := positive hx
  constructor
  · rw [matrix_form, he, dotProduct_smul, smul_eq_mul, ← show mass x = x ⬝ᵥ x from rfl, low]
    field_simp
    ring
  · intro y hy
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
      ((le_div_iff₀ (positive hy)).mpr (floor J d v hd hv symm sq y)) hb)

end
end SharedMenu

#print axioms SharedMenu.nonnegative
#print axioms SharedMenu.positive
#print axioms SharedMenu.witness
#print axioms SharedMenu.square
#print axioms SharedMenu.matrix_form
#print axioms SharedMenu.floor
#print axioms SharedMenu.slices
#print axioms SharedMenu.common
end

/- Original module: Comparison -/
section
/-!
Two independent endpoints per bit. We compare a *pass probability* on
concordant endpoints with the same table under a single consistent bit.
The list recursion proves the comparison for an arbitrary bounded table,
without assuming monotonicity of the table or factorization of its values.
-/
namespace Endpoint
open Finset
noncomputable section

structure Position where
  a : ℝ
  p : ℝ
  ha : 0 ≤ a
  small : a ≤ 1/2
  hp : 0 ≤ p
  bounded : p ≤ 1

def vote (s : Position) : ℝ := 2*s.a^2
def error (s : Position) : ℝ := 2*(s.p-s.a)^2

theorem vote_mem (s : Position) : 0 ≤ vote s ∧ vote s ≤ 1 := by
  unfold vote
  constructor
  · nlinarith [sq_nonneg s.a]
  · nlinarith [s.ha, s.small]

theorem one_bit (s : Position) (u v : ℝ)
    (hu : 0 ≤ u) (hu' : u ≤ 1) (hv : 0 ≤ v) (hv' : v ≤ 1) :
    s.p^2*u+(1-s.p)^2*v ≤ vote s*u+(1-vote s)*v + error s := by
  have h1 : s.p^2 - vote s ≤ error s := by
    unfold vote error
    nlinarith [sq_nonneg (s.p-2*s.a)]
  have h0 : (1-s.p)^2 - (1-vote s) ≤ error s := by
    unfold vote error
    nlinarith [s.hp, s.small, mul_nonneg s.hp (show 0 ≤ 1-2*s.a by linarith [s.small]),
      sq_nonneg s.p]
  have total : s.p^2 + (1-s.p)^2 ≤ 1 := by nlinarith [s.hp,s.bounded]
  have he : 0 ≤ error s := by unfold error; nlinarith [sq_nonneg (s.p-s.a)]
  by_cases h : s.p^2 ≤ vote s
  · have hx := mul_le_mul_of_nonneg_right h hu
    have hy := mul_le_mul_of_nonneg_right h0 hv
    nlinarith only [hx,hy,mul_le_mul_of_nonneg_left hv' he]
  · have hx := mul_le_mul_of_nonneg_right h1 hu
    have hy := mul_le_mul_of_nonneg_right (show (1-s.p)^2 ≤ 1-vote s by linarith) hv
    nlinarith only [hx,hy,mul_le_mul_of_nonneg_left hu' he]

/-- The endpoint law is a subprobability. Discordant pairs have pass probability zero. -/
def pair : List Position → (List Bool → ℝ) → ℝ
  | [], f => f []
  | s::ss, f =>
    s.p^2 * pair ss (fun bs => f (true::bs)) +
    (1-s.p)^2 * pair ss (fun bs => f (false::bs))

def consistent : List Position → (List Bool → ℝ) → ℝ
  | [], f => f []
  | s::ss, f =>
    vote s * consistent ss (fun bs => f (true::bs)) +
    (1-vote s) * consistent ss (fun bs => f (false::bs))

def charge : List Position → ℝ
  | [] => 0
  | s::ss => error s + charge ss

theorem consistent_mem (ss : List Position) (f : List Bool → ℝ)
    (hf : ∀ bs, 0 ≤ f bs ∧ f bs ≤ 1) :
    0 ≤ consistent ss f ∧ consistent ss f ≤ 1 := by
  induction ss generalizing f with
  | nil => exact hf []
  | cons s ss ih =>
    have hu := ih (fun bs => f (true::bs)) (fun bs => hf (true::bs))
    have hv := ih (fun bs => f (false::bs)) (fun bs => hf (false::bs))
    have h := vote_mem s
    have hd := sub_nonneg.mpr h.2
    rw [consistent]
    constructor
    · exact add_nonneg (mul_nonneg h.1 hu.1) (mul_nonneg hd hv.1)
    · exact (add_le_add (mul_le_mul_of_nonneg_left hu.2 h.1)
        (mul_le_mul_of_nonneg_left hv.2 hd)).trans (by ring_nf; exact le_rfl)

theorem charge_nonneg (ss : List Position) : 0 ≤ charge ss := by
  induction ss with
  | nil => exact le_rfl
  | cons s ss ih =>
    rw [charge]
    exact add_nonneg (by unfold error; nlinarith [sq_nonneg (s.p-s.a)]) ih

/-- Hybrid bound for any arity and any bounded real pass table. -/
theorem row (ss : List Position) (f : List Bool → ℝ)
    (hf : ∀ bs, 0 ≤ f bs ∧ f bs ≤ 1) :
    pair ss f ≤ consistent ss f + charge ss := by
  induction ss generalizing f with
  | nil => simp [pair, consistent, charge]
  | cons s ss ih =>
    let g : List Bool → ℝ := fun bs => f (true::bs)
    let h : List Bool → ℝ := fun bs => f (false::bs)
    have hg : ∀ bs, 0 ≤ g bs ∧ g bs ≤ 1 := fun bs => hf (true::bs)
    have hh : ∀ bs, 0 ≤ h bs ∧ h bs ≤ 1 := fun bs => hf (false::bs)
    have hu := consistent_mem ss g hg
    have hv := consistent_mem ss h hh
    have step := one_bit s _ _ hu.1 hu.2 hv.1 hv.2
    have mass : s.p^2 + (1-s.p)^2 ≤ 1 := by nlinarith [s.hp,s.bounded]
    have bound := mul_le_mul_of_nonneg_right mass (charge_nonneg ss)
    have ig := mul_le_mul_of_nonneg_left (ih g hg) (sq_nonneg s.p)
    have ih' := mul_le_mul_of_nonneg_left (ih h hh) (sq_nonneg (1-s.p))
    change s.p^2 * pair ss g + (1-s.p)^2 * pair ss h ≤
      vote s * consistent ss g + (1-vote s) * consistent ss h + (error s + charge ss)
    linarith only [step, bound, ig, ih']

/-- The universal quadratic error coefficient 2 is sharp for two samples:
at fixed minority density, starts p=0 and p=2a already force it. -/
theorem sharp (a q C : ℝ) (ha : 0 < a)
    (majority : 1 ≤ 1-q+C*(0-a)^2)
    (minority : (2*a)^2 ≤ q+C*(2*a-a)^2) : 2 ≤ C := by
  by_contra! h
  have h' := mul_lt_mul_of_pos_right h (sq_pos_of_pos ha)
  nlinarith only [majority,minority,h']

end
end Endpoint

#print axioms Endpoint.vote_mem
#print axioms Endpoint.one_bit
#print axioms Endpoint.consistent_mem
#print axioms Endpoint.charge_nonneg
#print axioms Endpoint.row
#print axioms Endpoint.sharp
end

/- Original module: Budget -/
section
/-!
Quantitative bookkeeping for the two-endpoint extension. Variance here
means a sum over vertices, never the sum divided by the cloud size.
-/
namespace Budget
open Finset Repair
noncomputable section

/-- The number of incidences and the weight cap after splitting rows. -/
theorem split {I : Type} [Fintype I] (a c : I → ℝ) (N : ℝ)
    (n : (Fintype.card I : ℝ) = N) (hn : 0 < N) (total : ∑ i, a i = 1)
    (pos : ∀ i, 0 < c i) (ceil : ∀ i, N*a i ≤ c i ∧ c i ≤ N*a i + 1) :
    (∑ i, c i) ≤ 2*N ∧ (∀ i, a i / c i ≤ 1/N) := by
  constructor
  · have h := sum_le_sum (s := univ) (fun i _ => (ceil i).2)
    rw [sum_add_distrib, ← mul_sum, total, sum_const, card_univ, nsmul_eq_mul, n] at h
    linarith
  · intro i
    rw [div_le_div_iff₀ (pos i) hn, one_mul, mul_comm]
    exact (ceil i).1

theorem pad (n d : ℕ) (prev : (n-1)^2 < d) (h : 0 < n) : n^2 ≤ 2*d := by
  cases n with
  | zero => contradiction
  | succ s =>
    simp only [Nat.add_sub_cancel] at prev
    have h' : s^2 + 1 ≤ d := prev
    by_cases hs : s = 0
    · subst s; simp at *; omega
    · obtain ⟨j, hj⟩ := Nat.exists_eq_succ_of_ne_zero hs
      subst s
      simp only [Nat.succ_eq_add_one] at *
      nlinarith

/-- h minority vertices in a cloud of size v, with density a. -/
theorem centered {V : Type} [Fintype V] (x : V → ℝ) (a : ℝ)
    (bit : ∀ i, x i ^ 2 = x i)
    (count : ∑ i, x i = Fintype.card V * a) :
    ∑ i, (x i - a)^2 = (∑ i, x i)*(1-a) := by
  calc
    _ = ∑ i, (x i - (2*a)*x i + a^2) := by
      apply sum_congr rfl
      intro i _
      nlinarith only [bit i]
    _ = _ := by
      rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, sum_const, card_univ,
        nsmul_eq_mul, count]
      ring

def rate (t : ℕ) : ℝ := (25/32 : ℝ)^t
def price (t : ℕ) : ℝ := (9/4 : ℝ) * rate t

theorem rate_pos (t : ℕ) : 0 < rate t := pow_pos (by norm_num) _

/-- The only graph input to this recurrence is the single-step bound. -/
theorem decay (s : ℕ → ℝ) (t : ℕ)
    (step : ∀ i, s (i+1) ≤ (25/32)*s i) : s t ≤ rate t * s 0 := by
  induction t with
  | zero => simp [rate]
  | succ t ih =>
    calc
      s (t+1) ≤ 25/32 * s t := step t
      _ ≤ 25/32 * (rate t * s 0) := mul_le_mul_of_nonneg_left ih (by norm_num)
      _ = _ := by unfold rate; rw [pow_succ]; ring

/-- Correct price for one cloud, in units of 1/N. -/
theorem payment {V : Type} [Fintype V] (p : ℕ → V → ℝ) (a cut : ℝ)
    (t : ℕ)
    (step : ∀ i, ∑ j, (p (i+1) j - a)^2 ≤ (25/32)*∑ j, (p i j - a)^2)
    (lap : (8/9) * ∑ j, (p 0 j - a)^2 ≤ cut) :
    ∑ j, 2*(p t j - a)^2 ≤ price t * cut := by
  have h := decay (fun i => ∑ j, (p i j - a)^2) t step
  have pos := rate_pos t
  rw [← mul_sum]
  unfold price
  have le := mul_le_mul_of_nonneg_left lap pos.le
  linarith only [h, le]

/-- Summing over all rows in one classical block. 'ref' is the table
cost averaged under a single law on global bit strings. 'new' includes
the discordant-endpoint rejection but not the edge cost. -/
theorem paid {I C : Type} [Fintype I] [Fintype C]
    (ref new : I → ℝ) (cut : C → ℝ) (debit : I → C → ℝ)
    (m : ℝ) (t : ℕ)
    (min : m ≤ ∑ i, ref i)
    (row : ∀ i, ref i ≤ new i + ∑ j, debit i j)
    (cover : ∀ j, ∑ i, debit i j ≤ price t * cut j) :
    m ≤ (∑ i, new i) + price t * ∑ j, cut j := by
  have h := sum_le_sum (s := univ) (fun i _ => row i)
  rw [sum_add_distrib, sum_comm (f := debit)] at h
  have a := sum_le_sum (s := univ) (fun j _ => cover j)
  rw [← mul_sum] at a
  exact min.trans (h.trans (add_le_add le_rfl a))

/-- With a larger primary string the tester only needs half its price. -/
theorem enlarged (b u m L₀ L copies D : ℝ)
    (hb : 0 ≤ b) (hu : u ≤ L₀) (hm : m ≤ L₀)
    (newL : L = 2*(1+b)*L₀)
    (hs : copies ≤ L+m) (bits : D = u + b*copies) :
    D ≤ (b + 1/2)*L := by
  rw [bits]
  have h1 := mul_le_mul_of_nonneg_left hs hb
  have h2 := mul_le_mul_of_nonneg_left hm hb
  linarith only [hu,newL,h1,h2]

theorem tester (b J κ D L d T : ℝ) (hD : 0 < D) (hL : 0 < L)
    (hd : 0 ≤ d) (hJ : 0 ≤ J) (hκ : 1+2*b ≤ J*κ)
    (size : D ≤ (b+1/2)*L) (sound : κ*d/D ≤ T) :
    d/L ≤ J/2*T := by
  have h := mul_le_mul_of_nonneg_left sound (show 0 ≤ J/2 by linarith)
  apply le_trans _ h
  rw [← mul_div_assoc, div_le_div_iff₀ hL hD]
  have h1 := mul_le_mul_of_nonneg_right size hd
  have h2 := mul_le_mul_of_nonneg_right hκ (mul_nonneg hL.le hd)
  linarith only [h1,h2]

/-- Use the original, deliberately loose, edge-slot count for comparability. -/
theorem overhead (k J : ℝ) (t : ℕ)
    (hJ : 1 ≤ J) (walks : 216 * k * rate t ≤ 1) :
    (1+J/2)*(1+32*k*price t) ≤ 1+J := by
  have h := mul_le_mul_of_nonneg_right walks (show 0 ≤ 1+J/2 by linarith)
  unfold price
  linarith only [h,hJ]

/-- Redistribute the unused equality budget across the fixed number of
slots. This avoids even a zero-price padding row at exact equality. -/
theorem slots (J k : ℝ) (t : ℕ) (hJ : 1 ≤ J) (hk : 0 < k)
    (walks : 216*k*rate t ≤ 1) :
    (1+J/2)*price t ≤ J/(64*k) := by
  rw [le_div_iff₀ (by linarith : 0 < 64*k)]
  linarith only [overhead k J t hJ walks]

end
end Budget

#print axioms Budget.split
#print axioms Budget.pad
#print axioms Budget.centered
#print axioms Budget.rate_pos
#print axioms Budget.decay
#print axioms Budget.payment
#print axioms Budget.paid
#print axioms Budget.enlarged
#print axioms Budget.tester
#print axioms Budget.overhead
#print axioms Budget.slots
end

/- Original module: Fourier -/
section
/-!
A rational allocation for the four shears in frequency space.
For an ordered pair with 0 ≤ y ≤ x ≤ n/2, every changed coordinate
lies in [-n,3n/2]. The function radius is its circular absolute value there.
All weights here are twice the weights 1, 3/2, 2 in the accompanying text.
-/
namespace Shear

def mag (z : ℤ) : ℤ := if z < 0 then -z else z
def radius (n z : ℤ) := min (mag z) (mag (n - mag z))
def w (a b : ℤ) : ℤ := if a < b then 2 else if b < a then 4 else 3
def pair (n a b : ℤ) : ℤ :=
  w a (radius n (a+2*b)) + w a (radius n (a-2*b))

theorem weight (a b : ℤ) :
    2 ≤ w a b ∧ w a b ≤ 4 ∧ 8 ≤ w a b * w b a := by
  unfold w
  split_ifs <;> omega

theorem cap (n a b : ℤ) : 4 ≤ pair n a b ∧ pair n a b ≤ 8 := by
  unfold pair
  have h₁ := weight a (radius n (a+2*b))
  have h₂ := weight a (radius n (a-2*b))
  omega

theorem distance (n z : ℤ) (hn : 0 < n) (hz : -n ≤ z) (hu : 2*z ≤ 3*n) :
    0 ≤ radius n z ∧ 2*radius n z ≤ n := by
  unfold radius mag
  split_ifs <;> omega

theorem grow (n a b : ℤ) (h : a < radius n b) : w a (radius n b) = 2 := by
  simp [w,h]

theorem down (n a b : ℤ) (h : radius n b < a) : w a (radius n b) = 4 := by
  simp [w,h,not_lt.mpr h.le]

theorem tie (n a b : ℤ) (h : radius n b = a) : w a (radius n b) = 3 := by
  simp [w,h]

/-- Always available even outside the strict diamond. -/
theorem vertical (n x y : ℤ) (hy : 0 ≤ y) (hxy : y < x) (hx : 2*x < n) :
    y < radius n (y-2*x) := by
  unfold radius mag
  split_ifs <;> omega

theorem axis (n x : ℤ) (hx : 0 < x) (hi : 2*x < n) :
    pair n x 0 = 6 ∧ pair n 0 x = 4 := by
  have he : radius n x = x := by unfold radius mag; split_ifs <;> omega
  have hp : 0 < radius n (2*x) := by unfold radius mag; split_ifs <;> omega
  have hm : 0 < radius n (0-2*x) := vertical n x 0 le_rfl hx hi
  simp only [zero_sub] at hm
  simp [pair, tie n x x he, grow n 0 _ hp, grow n 0 _ hm]

theorem diagonal (n x : ℤ) (hx : 0 < x) (h : 2*x ≤ n) :
    pair n x x ≤ 7 ∧ (4*x < n → pair n x x = 5) := by
  have he : radius n (x-2*x) = x := by unfold radius mag; split_ifs <;> omega
  unfold pair
  rw [tie n x _ he]
  constructor
  · have ht := weight x (radius n (x+2*x))
    omega
  · intro hi
    have hp : x < radius n (x+2*x) := by unfold radius mag; split_ifs <;> omega
    rw [grow n x _ hp]
    norm_num

theorem inside (n x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y) (ord : y ≤ x)
    (h : 2*(x+y) < n) : pair n x y + pair n y x ≤ 10 := by
  by_cases h0 : y = 0
  · subst y
    obtain ⟨h₁,h₂⟩ := axis n x hx (by omega)
    omega
  by_cases eq : x = y
  · subst y
    have hd := (diagonal n x hx (by omega)).2 (by omega)
    omega
  have h₁ : x < radius n (x+2*y) := by unfold radius mag; split_ifs <;> omega
  have h₂ : radius n (x-2*y) < x := by unfold radius mag; split_ifs <;> omega
  have h₃ : y < radius n (y+2*x) := by unfold radius mag; split_ifs <;> omega
  have h₄ := vertical n x y hy (by omega) (by omega)
  unfold pair
  rw [grow n x _ h₁, down n x _ h₂, grow n y _ h₃, grow n y _ h₄]
  omega

theorem outside (n x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y) (ord : y ≤ x)
    (bound : 2*x < n) : pair n x y ^ 2 + pair n y x ^ 2 ≤ 100 := by
  have hc := cap n x y
  have hc' := cap n y x
  by_cases eq : x = y
  · subst y
    have h := (diagonal n x hx (by omega)).1
    nlinarith
  · have h : pair n y x ≤ 6 := by
      unfold pair
      rw [grow n y _ (vertical n x y hy (by omega) bound)]
      have hw := weight y (radius n (y+2*x))
      omega
    nlinarith

end Shear

namespace Shear
open Real
noncomputable section

theorem allocate (a b : ℤ) (u v : ℝ) :
    4*√2*u*v ≤ (w a b : ℝ)*u^2 + (w b a : ℝ)*v^2 := by
  have hx : (2 : ℝ) ≤ w a b := by exact_mod_cast (weight a b).1
  have hp : (8 : ℝ) ≤ (w a b : ℝ)*w b a := by exact_mod_cast (weight a b).2.2
  have h := sq_nonneg ((w a b : ℝ)*u-2*√2*v)
  have gain := mul_le_mul_of_nonneg_right hp (sq_nonneg v)
  apply le_of_mul_le_mul_left _ (show (0:ℝ) < w a b by linarith)
  have hr := congrArg (fun z : ℝ => z * v^2) (sq_sqrt (show (0:ℝ) ≤ 2 by norm_num))
  linarith only [h,gain,hr]

theorem exterior_cos (X Y : ℝ) (hy : 0 ≤ Y) (hx : X ≤ π/2) (hb : Y ≤ π/2)
    (h : π/2 ≤ X+Y) : cos X ^ 2 + cos Y ^ 2 ≤ 1 := by
  have hc := cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ π/2-X by linarith)
      (show Y ≤ π by linarith [pi_pos])
      (show π/2-X ≤ Y by linarith)
  rw [cos_pi_div_two_sub] at hc
  have hp := cos_nonneg_of_mem_Icc (x := Y) (by constructor <;> linarith [pi_pos])
  nlinarith [cos_sq_add_sin_sq X]

theorem cauchy (a b x y : ℝ) (ha : a^2+b^2 ≤ 100)
    (hx : x^2+y^2 ≤ 1) : a*x + b*y ≤ 10 := by
  have ht : 0 ≤ a^2+b^2 := add_nonneg (sq_nonneg a) (sq_nonneg b)
  have h₁ := mul_le_mul_of_nonneg_left hx ht
  have hs : (a*x+b*y)^2 ≤ 100 := by
    linarith only [h₁,ha,sq_nonneg (a*y-b*x)]
  nlinarith

def angle (n x : ℤ) : ℝ := (x:ℝ)*π/(n:ℝ)

theorem angle_le {n x : ℤ} (hn : 0 < n) (hx : 2*x ≤ n) :
    angle n x ≤ π/2 := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have hx' : 2*(x:ℝ) ≤ n := by exact_mod_cast hx
  rw [angle, div_le_iff₀ hn']
  linarith only [mul_le_mul_of_nonneg_right hx' pi_pos.le]

theorem angle_boundary {n x y : ℤ} (hn : 0 < n) (h : n ≤ 2*(x+y)) :
    π/2 ≤ angle n x + angle n y := by
  have hn' : (0:ℝ) < n := by exact_mod_cast hn
  have h' : (n:ℝ) ≤ 2*((x:ℝ)+y) := by exact_mod_cast h
  rw [angle,angle,← add_div, le_div_iff₀ hn']
  linarith only [mul_le_mul_of_nonneg_right h' pi_pos.le]

/-- In the frequency splitting bound, the two shears changing x
carry cos(π y/n), and vice versa. -/
theorem coefficient (n x y : ℤ) (hx : 0 < x) (hy : 0 ≤ y) (ord : y ≤ x)
    (bound : 2*x ≤ n) :
    (pair n x y : ℝ)*cos (angle n y) + (pair n y x : ℝ)*cos (angle n x) ≤ 10 := by
  have hn : 0 < n := by omega
  have p : 0 ≤ (pair n x y : ℝ) := by exact_mod_cast (show 0 ≤ pair n x y by have := cap n x y; omega)
  have q : 0 ≤ (pair n y x : ℝ) := by exact_mod_cast (show 0 ≤ pair n y x by have := cap n y x; omega)
  have a := mul_le_mul_of_nonneg_left (cos_le_one (angle n y)) p
  have b := mul_le_mul_of_nonneg_left (cos_le_one (angle n x)) q
  by_cases hi : 2*(x+y) < n
  · have h : (pair n x y : ℝ) + pair n y x ≤ 10 := by exact_mod_cast inside n x y hx hy ord hi
    linarith
  by_cases edge : 2*x = n
  · have he : angle n x = π/2 := by
      have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have h' : 2*(x:ℝ) = n := by exact_mod_cast edge
      rw [angle, div_eq_iff hn'.ne']
      rw [← h']
      ring
    rw [he, cos_pi_div_two, mul_zero, add_zero]
    have h : (pair n x y : ℝ) ≤ 8 := by exact_mod_cast (cap n x y).2
    linarith
  · apply cauchy
    · exact_mod_cast outside n x y hx hy ord (by omega)
    · have hn' : (0:ℝ) < n := by exact_mod_cast hn
      have hnny : 0 ≤ angle n y :=
        div_nonneg (mul_nonneg (Int.cast_nonneg hy) pi_pos.le) hn'.le
      rw [add_comm]
      exact exterior_cos _ _ hnny (angle_le hn bound) (angle_le hn (by omega))
        (angle_boundary hn (by omega))

end
end Shear

#print axioms Shear.weight
#print axioms Shear.cap
#print axioms Shear.distance
#print axioms Shear.grow
#print axioms Shear.down
#print axioms Shear.tie
#print axioms Shear.vertical
#print axioms Shear.axis
#print axioms Shear.diagonal
#print axioms Shear.inside
#print axioms Shear.outside
#print axioms Shear.allocate
#print axioms Shear.exterior_cos
#print axioms Shear.cauchy
#print axioms Shear.angle_le
#print axioms Shear.angle_boundary
#print axioms Shear.coefficient
end

/- Original module: Assembly -/
section
/-!
A finite sum over classical blocks, plus the permutation reindexing for
the spectral estimate. The shared global law and the Fourier transform
are specified in the written proof.
-/
noncomputable section
open Finset Repair

namespace Assembly
variable {I C X Y : Type} [Fintype I] [Fintype C] [Fintype X]

/-- One common distribution lets us take expectations *before* the minimum. -/
theorem mixture (old : X → I → ℝ) (m : ℝ)
    (best : Attains (fun x => ∑ i, old x i) m)
    (law : X → ℝ) (prob : ∀ x, 0 ≤ law x) (total : ∑ x, law x = 1) :
    m ≤ ∑ i, ∑ x, law x * old x i := by
  rw [sum_comm]
  have h := sum_le_sum (s := univ)
    (fun x _ => mul_le_mul_of_nonneg_left (best.1 x) (prob x))
  simp only [← sum_mul, total, one_mul, mul_sum] at h
  exact h

/-- Scale the per-row pass bound for a piece of cost at most one
in units of W/N. 'bits' are the distinct incidences of this one piece. -/
theorem discrepancy (bits : List Endpoint.Position) (f : List Bool → ℝ)
    (hf : ∀ bs, 0 ≤ f bs ∧ f bs ≤ 1) (weight : ℝ)
    (hw : 0 ≤ weight) (cap : weight ≤ 1) :
    weight * (1-Endpoint.consistent bits f) ≤
      weight * (1-Endpoint.pair bits f) + Endpoint.charge bits := by
  have h := mul_le_mul_of_nonneg_left (Endpoint.row bits f hf) hw
  have g := mul_le_mul_of_nonneg_right cap (Endpoint.charge_nonneg bits)
  linarith only [g,h]

/-- Exact conditional optimum for the weighted endpoint construction.
The letter P is an edge price in the same units as the pieces. -/
theorem endpoint_min (old : X → I → ℝ) (new : Y → I → ℝ)
    (law : Y → X → ℝ) (copy : X → Y)
    (cut : Y → C → ℝ) (debit : Y → I → C → ℝ)
    (m P : ℝ) (t : ℕ) (hP : Budget.price t ≤ P)
    (best : Attains (fun x => ∑ i, old x i) m)
    (prob : ∀ y x, 0 ≤ law y x) (total : ∀ y, ∑ x, law y x = 1)
    (row : ∀ y i, (∑ x, law y x * old x i) ≤ new y i + ∑ j, debit y i j)
    (nonneg : ∀ y j, 0 ≤ cut y j)
    (cover : ∀ y j, ∑ i, debit y i j ≤ Budget.price t * cut y j)
    (same : ∀ x i, new (copy x) i = old x i)
    (zero : ∀ x j, cut (copy x) j = 0) :
    Attains (fun y => (∑ i, new y i) + P * ∑ j, cut y j) m := by
  constructor
  · intro y
    have expected := mixture old m best (law y) (prob y) (total y)
    have h := Budget.paid (fun i => ∑ x, law y x * old x i)
      (new y) (cut y) (debit y) m t expected (row y) (cover y)
    exact h.trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right hP
      (sum_nonneg (fun j _ => nonneg y j))))
  · obtain ⟨x,hx⟩ := best.2
    refine ⟨copy x, ?_⟩
    simp [same, zero, hx]

/-- One slot per equality or padding check. -/
theorem exact_budget (J k N : ℝ) (hp : 0 < k) (hn : 0 < N) :
    (1+J/2) + (32*k*N) * (J/(64*k*N)) = 1+J := by
  field_simp
  ring
end Assembly

namespace Shear
variable {Z : Type} [Fintype Z]

def coefficientAt (σ : Z ≃ Z) (u : Z → ℤ) (c : Z → ℝ) (z : Z) :=
  c z * ((w (u z) (u (σ z)) : ℝ) + w (u z) (u (σ.symm z)))

/-- Reindex one inverse shear exactly, preserving its cosine. -/
theorem reindex (σ : Z ≃ Z) (u : Z → ℤ) (c G : Z → ℝ)
    (nonneg : ∀ z, 0 ≤ c z) (invariant : ∀ z, c (σ z) = c z) :
    (∑ z, c z * (4*Real.sqrt 2*G z*G (σ z))) ≤
    ∑ z, coefficientAt σ u c z * G z^2 := by
  let b := fun z => c z * ((w (u z) (u (σ.symm z)) : ℝ) * G z^2)
  have hb : (∑ z, b (σ z)) = ∑ z, b z := Equiv.sum_comp σ b
  let a := fun z => c z * ((w (u z) (u (σ z)) : ℝ) * G z^2)
  calc
    _ ≤ ∑ z, (a z + b (σ z)) := by
      apply sum_le_sum
      intro z _
      dsimp only [a,b]
      rw [invariant, Equiv.symm_apply_apply, ← mul_add]
      exact mul_le_mul_of_nonneg_left (allocate _ _ _ _) (nonneg z)
    _ = _ := by
      rw [sum_add_distrib, hb, ← sum_add_distrib]
      apply sum_congr rfl
      intro z _
      dsimp only [a,b,coefficientAt]
      ring

/-- The origin can have a larger coefficient since G vanishes there. -/
theorem combined (σ τ : Z ≃ Z) (u v : Z → ℤ) (c d G : Z → ℝ)
    (nc : ∀ z, 0 ≤ c z) (ic : ∀ z, c (σ z) = c z)
    (nd : ∀ z, 0 ≤ d z) (id' : ∀ z, d (τ z) = d z)
    (bound : ∀ z, G z ≠ 0 →
      coefficientAt σ u c z + coefficientAt τ v d z ≤ 10) :
    (∑ z, c z * (4*Real.sqrt 2*G z*G (σ z))) +
    (∑ z, d z * (4*Real.sqrt 2*G z*G (τ z))) ≤ 10 * ∑ z, G z^2 := by
  apply (add_le_add (reindex σ u c G nc ic) (reindex τ v d G nd id')).trans
  rw [← sum_add_distrib, mul_sum]
  apply sum_le_sum
  intro z _
  by_cases h : G z = 0
  · simp [h]
  rw [← add_mul]
  exact mul_le_mul_of_nonneg_right (bound z h) (sq_nonneg _)
end Shear

end
#print axioms Assembly.mixture
#print axioms Assembly.discrepancy
#print axioms Assembly.endpoint_min
#print axioms Assembly.exact_budget
#print axioms Shear.reindex
#print axioms Shear.combined
end
