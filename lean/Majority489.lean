import Mathlib

/-! Local lemmas for discussion 489. The graph argument uses the off-diagonal
entries only. Scalar functions of the paired trials are treated separately.
Matrix theorem at the end treats a real qubit. The connection to the compiled gates is analytical. -/
namespace Pin489
open Finset

section Orbit
variable {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]

def off (H : V → V → ℝ) (x y : V) : ℝ := if x = y then 0 else H x y
def energy (H : V → V → ℝ) (x : V) : ℝ := ∑ y, off H x y ^ 2

structure Moves (H : V → V → ℝ) (T : J → Equiv.Perm V) (w : J → ℝ) : Prop where
  comm : ∀ i j x, T i (T j x) = T j (T i x)
  repr : ∀ x y, x ≠ y → H x y = ∑ i, if T i x = y then w i else 0

variable {H : V → V → ℝ} {T : J → Equiv.Perm V} {w : J → ℝ}

omit [Fintype V] in
theorem Moves.invariance (h : Moves H T w) (j : J) (x y : V) :
    off H (T j x) (T j y) = off H x y := by
  by_cases e : x = y
  · simp [off, e]
  have ne : T j x ≠ T j y := fun p => e ((T j).injective p)
  rw [off, off, ite_eq_right ne, ite_eq_right e, h.repr _ _ ne, h.repr _ _ e]
  refine sum_congr rfl fun i _ => ?_
  simp [h.comm i j]

theorem Moves.row (h : Moves H T w) (j : J) (x : V) :
    energy H (T j x) = energy H x := by
  unfold energy
  rw [← Equiv.sum_comp (T j) (fun y => off H (T j x) y ^ 2)]
  exact sum_congr rfl fun y _ => congrArg (fun v : ℝ => v ^ 2) (h.invariance j x y)

theorem Moves.edge (h : Moves H T w) (x y : V) (e : H x y ≠ 0) :
    energy H x = energy H y := by
  by_cases xy : x = y
  · rw [xy]
  by_cases ht : ∃ i, T i x = y
  · obtain ⟨i, rfl⟩ := ht
    exact (h.row i x).symm
  exfalso
  apply e
  rw [h.repr _ _ xy]
  exact sum_eq_zero fun i _ => ite_eq_right (fun hp => ht ⟨i,hp⟩)

theorem Moves.walk (h : Moves H T w) (X : ℕ → V) (r : ℕ)
    (step : ∀ k, k < r → H (X k) (X (k+1)) ≠ 0) :
    energy H (X 0) = energy H (X r) := by
  induction r with
  | zero => rfl
  | succ n ih =>
    exact (ih fun k hk => step k (by omega)).trans (h.edge _ _ (step n (by omega)))
end Orbit

/- The coefficients in the paired-trial experiment. -/
def u (q : ℝ) := q * (1-q)
def aa (q s : ℝ) := (1-q)^2+s
def bb (q s : ℝ) := q^2+s
def cc (q s : ℝ) := u q-s

theorem factor (q s : ℝ) : aa q s * bb q s = cc q s ^ 2+s := by
  unfold aa bb cc u
  ring

theorem commonSum (q s : ℝ) : aa q s + 2*cc q s + bb q s = 1 := by
  unfold aa bb cc u
  ring

theorem coupling (h k : ℝ) (q s : ℝ) :
    aa q s*h^2 + 2*cc q s*h*k + bb q s*k^2 =
    ((1-q)*h+q*k)^2 + s*(h-k)^2 := by
  unfold aa bb cc u
  ring

theorem tieDerivative (a b c d q s : ℝ) :
    HasDerivAt (fun t => aa q t * a + cc q t * b + cc q t * c + bb q t * d)
      (a-b-c+d) s := by
  unfold aa bb cc
  convert ((((hasDerivAt_const s ((1-q)^2)).add (hasDerivAt_id' s)).mul_const a).add
    (((hasDerivAt_const s (u q)).sub (hasDerivAt_id' s)).mul_const b) |>.add
    (((hasDerivAt_const s (u q)).sub (hasDerivAt_id' s)).mul_const c) |>.add
    (((hasDerivAt_const s (q^2)).add (hasDerivAt_id' s)).mul_const d)) using 1
  ring

theorem swapped (q s : ℝ) :
    aa (1-q) s = bb q s ∧ bb (1-q) s = aa q s ∧ cc (1-q) s = cc q s := by
  unfold aa bb cc u
  constructor
  · ring
  exact ⟨rfl, by ring⟩

theorem swappedGain {A B L M : ℝ} (ha : A ≠ B) (hb : 0 < B) (hm : 0 < M)
    (h : B*L=A*M) :
    0 < (A-B)*(L-M) := by
  apply pos_of_mul_pos_right _ hb.le
  have eq : B*((A-B)*(L-M)) = (A-B)^2*M := by linear_combination (A-B)*h
  rw [eq]
  exact mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr ha)) hm


/-- Paired central probability for 2m trials, parametrized by u = q(1-q). -/
def tie (m : ℕ) (v s : ℝ) : ℝ :=
  (Nat.choose (2*m) m : ℝ) * ∑ j ∈ range (m+1),
    (Nat.choose m j : ℝ)^2 * ((v-s)^2+s)^j * ((v-s)^2)^(m-j)

theorem tie_lt {m : ℕ} (hm : 0 < m) {s x y : ℝ}
    (hs : 0 ≤ s) (hx : s ≤ x) (hxy : x < y) :
    tie m x s < tie m y s := by
  have hxx : 0 ≤ x-s := sub_nonneg.mpr hx
  have ht : (x-s)^2 < (y-s)^2 :=
    pow_lt_pow_left₀ (sub_lt_sub_right hxy s) hxx (by decide)
  unfold tie
  apply mul_lt_mul_of_pos_left _ (by exact_mod_cast Nat.choose_pos (show m ≤ 2*m by omega))
  apply Finset.sum_lt_sum
  · intro i _
    have h0 : 0 ≤ (x-s)^2+s := by positivity
    have h1 : 0 ≤ (y-s)^2+s := by positivity
    have hb := ht.le
    have hb' := add_le_add_left ht.le s
    gcongr
  · refine ⟨0, by simp, ?_⟩
    simpa using pow_lt_pow_left₀ ht (sq_nonneg _) hm.ne'

def tieSlope (m : ℕ) (v s : ℝ) : ℝ := ((2*m+1:ℕ):ℝ) * tie m v s
structure Curve (m : ℕ) (v : ℝ) (F : ℝ → ℝ) : Prop where
  initial : F 0 = 0
  derivative : ∀ s : ℝ, HasDerivAt F (tieSlope m v s) s

theorem increasingDifference {a : ℝ} (ha : 0 < a) {F G : ℝ → ℝ} (hzero : F 0 = G 0)
    {f g : ℝ → ℝ} (hf : ∀ s, HasDerivAt F (f s) s)
    (hg : ∀ s, HasDerivAt G (g s) s)
    (hlt : ∀ s, 0 < s → s < a → f s < g s) : F a < G a := by
  have mono : StrictMonoOn (G-F) (Set.Icc 0 a) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun s _ => ((hg s).sub (hf s)).continuousAt.continuousWithinAt
    intro s hs
    rw [interior_Icc] at hs
    rw [((hg s).sub (hf s)).deriv]
    exact sub_pos.mpr (hlt s hs.1 hs.2)
  have zz := mono (Set.left_mem_Icc.mpr ha.le) (Set.right_mem_Icc.mpr ha.le) ha
  simp only [Pi.sub_apply,hzero,sub_self] at zz
  exact sub_pos.mp zz

theorem curve_lt {m : ℕ} (hm : 0 < m) {a x y : ℝ} (ha : 0 < a)
    (hx : a ≤ x) (hxy : x < y)
    {F G : ℝ → ℝ} (hF : Curve m x F) (hG : Curve m y G) :
    F a < G a := by
  apply increasingDifference ha (hF.initial.trans hG.initial.symm) hF.derivative hG.derivative
  intro s hs hsa
  exact mul_lt_mul_of_pos_left (tie_lt hm hs.le (hsa.le.trans hx) hxy) (by positivity)

theorem obstruction {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    {m : ℕ} (hm : 0 < m) {a x y : ℝ} (ha : 0 < a) (hx : a ≤ x) (hxy : x < y)
    {F G : ℝ → ℝ} (hF : Curve m x F) (hG : Curve m y G)
    (H : V → V → ℝ) (X : ℕ → V) (r : ℕ)
    (step : ∀ k, k < r → H (X k) (X (k+1)) ≠ 0)
    (lo : energy H (X 0) = F a) (hi : energy H (X r) = G a)
    (T : J → Equiv.Perm V) (w : J → ℝ) : ¬ Moves H T w := by
  intro h
  exact (curve_lt hm ha hx hxy hF hG).ne (lo.symm.trans ((h.walk X r step).trans hi))

#print axioms obstruction
#print axioms swappedGain
#print axioms tieDerivative
end Pin489


/- Finite differences for paired threshold counts. All integer thresholds are
allowed, including nonpositive ones. This avoids boundary conventions. -/
namespace Pin489

abbrev Grid := ℤ → ℤ → ℝ

def advance (q s : ℝ) (f : Grid) (i j : ℤ) : ℝ :=
  aa q s*f i j + cc q s*f (i-1) j + cc q s*f i (j-1) + bb q s*f (i-1) (j-1)

def delta (f : Grid) (i j : ℤ) : ℝ :=
  f i j - f (i-1) j - f i (j-1) + f (i-1) (j-1)

theorem commute (q s : ℝ) (f : Grid) :
    delta (advance q s f) = advance q s (delta f) := by
  funext i j
  simp only [delta,advance]
  ring

def runs (q s : ℝ) : ℕ → Grid → Grid
| 0, f => f
| n+1, f => advance q s (runs q s n f)

theorem commuteRuns (q s : ℝ) (n : ℕ) (f : Grid) :
    delta (runs q s n f) = runs q s n (delta f) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [runs,commute,ih,runs]

theorem stepDerivative {f : ℝ → Grid} {g : Grid} {s : ℝ}
    (h : ∀ i j, HasDerivAt (fun t => f t i j) (g i j) s) (q : ℝ) (i j : ℤ) :
    HasDerivAt (fun t => advance q t (f t) i j)
      (delta (f s) i j + advance q s g i j) s := by
  have da : HasDerivAt (aa q) 1 s := by
    simpa using! (hasDerivAt_const s ((1-q)^2)).add (hasDerivAt_id' s)
  have db : HasDerivAt (bb q) 1 s := by
    simpa using! (hasDerivAt_const s (q^2)).add (hasDerivAt_id' s)
  have dc : HasDerivAt (cc q) (-1) s := by
    simpa using! (hasDerivAt_const s (u q)).sub (hasDerivAt_id' s)
  convert ((((da.mul (h i j)).add (dc.mul (h (i-1) j))).add
    (dc.mul (h i (j-1)))).add (db.mul (h (i-1) (j-1)))) using 1
  all_goals first | rfl | (simp only [advance,delta] ; ring)

theorem runDerivative (q s : ℝ) (f : Grid) (n : ℕ) (i j : ℤ) :
    HasDerivAt (fun t => runs q t (n+1) f i j)
      (((n:ℝ)+1) * runs q s n (delta f) i j) s := by
  induction n generalizing i j with
  | zero =>
    simpa [runs,advance,delta] using
      tieDerivative (f i j) (f (i-1) j) (f i (j-1)) (f (i-1) (j-1)) q s
  | succ n ih =>
    have e := stepDerivative (f := fun t => runs q t (n+1) f)
      (g := fun i j => ((n:ℝ)+1)*runs q s n (delta f) i j) ih q i j
    rw [commuteRuns] at e
    convert e using 1
    all_goals first | rfl | (simp only [Nat.cast_add,Nat.cast_one,runs,advance] ; ring)

def threshold : Grid := fun i j => if i ≤ 0 ∧ j ≤ 0 then 1 else 0
def atom : Grid := fun i j => if i = 1 ∧ j = 1 then 1 else 0

theorem thresholdDelta : delta threshold = atom := by
  funext i j
  simp only [delta,threshold,atom]
  split_ifs <;> first | norm_num1; done | omega

theorem pairedDerivative (q s : ℝ) (m : ℕ) :
    HasDerivAt (fun t => runs q t (2*m+1) threshold (m+1) (m+1))
    (((2*m+1:ℕ):ℝ)*runs q s (2*m) atom (m+1) (m+1)) s := by
  simpa only [thresholdDelta,Nat.cast_succ] using
    runDerivative q s threshold (2*m) (m+1) (m+1)

def covariance (q : ℝ) (m : ℕ) (s : ℝ) :=
  runs q s (2*m+1) threshold (m+1) (m+1) -
  runs q 0 (2*m+1) threshold (m+1) (m+1)

/-- Only the evaluation of the tie count is needed to supply Curve's
derivative hypothesis. It is the usual count by the number of 11 trials. -/
theorem curveFromTie (q : ℝ) (m : ℕ)
    (count : ∀ s, runs q s (2*m) atom (m+1) (m+1) = tie m (u q) s) :
    Curve m (u q) (covariance q m) where
  initial := by simp [covariance]
  derivative := by
    intro s
    unfold covariance tieSlope
    rw [← count]
    exact (pairedDerivative q s m).sub_const _

#print axioms pairedDerivative
#print axioms curveFromTie
end Pin489


namespace Pin489
open Finset
abbrev Op := Module.End ℝ Grid

def jump (a : ℝ) (d e : ℤ) : Op where
  toFun f := fun i j => a*f (i-d) (j-e)
  map_add' _ _ := by funext i j; simp [mul_add]
  map_smul' _ _ := by funext i j; simp; ring

theorem jumpval (a : ℝ) (d e : ℤ) (f : Grid) (i j : ℤ) :
    jump a d e f i j = a*f (i-d) (j-e) := rfl

theorem jumps (a b : ℝ) (d e x y : ℤ) : Commute (jump a d e) (jump b x y) := by
  apply LinearMap.ext
  intro f
  funext i j
  simp only [mul_apply_eq_comp, jumpval]
  rw [show i-d-x = i-x-d by ring, show j-e-y = j-y-e by ring]
  ring

theorem jumps_n (a : ℝ) (d e : ℤ) (n : ℕ) (f : Grid) (i j : ℤ) :
    ((jump a d e)^n) f i j = a^n * f (i-n*d) (j-n*e) := by
  induction n generalizing i j with
  | zero => simp
  | succ n ih =>
    rw [pow_succ',mul_apply_eq_comp,jumpval,ih]
    push_cast
    rw [show i-d-n*d = i-(n+1)*d by ring,show j-e-n*e = j-(n+1)*e by ring]
    ring

theorem combine {P R : Op} (e : Commute P R) (n : ℕ) (f : Grid) (i j : ℤ) :
    ((P+R)^n) f i j = ∑ k ∈ range (n+1),
      (Nat.choose n k : ℝ)* ((P^k) ((R^(n-k)) f) i j) := by
  rw [e.add_pow,LinearMap.sum_apply,Finset.sum_apply,Finset.sum_apply]
  refine sum_congr rfl fun k _ => ?_
  simp only [mul_apply_eq_comp,natCast_apply_eq_smul,map_nsmul,Pi.smul_apply]
  rw [nsmul_eq_mul]

def pair (a b : ℝ) (d : ℤ) := jump b d 1 + jump a d 0

theorem pair_pow (a b : ℝ) (d : ℤ) (n : ℕ) (f : Grid) (i j : ℤ) :
    ((pair a b d)^n) f i j = ∑ k ∈ range (n+1),
      (Nat.choose n k : ℝ)* (b^k * (a^(n-k) * f (i-n*d) (j-k))) := by
  unfold pair
  rw [combine (jumps ..)]
  refine sum_congr rfl fun k hk => ?_
  have h : k ≤ n := by simpa using hk
  simp only [jumps_n,Nat.cast_sub h, mul_zero,mul_one,sub_zero]
  rw [show i-k*d-(n-k)*d = i-n*d by ring]

theorem step_pair (q s : ℝ) (n : ℕ) (f : Grid) :
    runs q s n f = ((pair (cc q s) (bb q s) 1 + pair (aa q s) (cc q s) 0)^n) f := by
  induction n with
  | zero => simp [runs]
  | succ n ih =>
    rw [runs,ih,pow_succ',mul_apply_eq_comp]
    funext i j
    simp only [advance,pair,LinearMap.add_apply,Pi.add_apply,jumpval,sub_zero]
    ring

theorem splitFirst (q s : ℝ) (m : ℕ) :
    runs q s (2*m) atom (m+1) (m+1) = (Nat.choose (2*m) m : ℝ) *
      ((pair (cc q s) (bb q s) 1 ^ m)
        ((pair (aa q s) (cc q s) 0 ^ m) atom) (m+1) (m+1)) := by
  have c : Commute (pair (cc q s) (bb q s) 1) (pair (aa q s) (cc q s) 0) :=
    ((jumps ..).add_right (jumps ..)).add_left ((jumps ..).add_right (jumps ..))
  rw [step_pair,combine c,sum_eq_single_of_mem m (by simp; omega)]
  · rw [show 2*m-m = m by omega]
  · intro k _ hk
    rw [pair_pow]
    simp [pair_pow,atom, show (m:ℤ)+1-k ≠ 1 by omega]

theorem inner (a c : ℝ) (m k : ℕ) (hk : k ≤ m) :
    ((pair a c 0)^m) atom 1 (m+1-k) =
      (Nat.choose m k : ℝ) * (c^(m-k) * a^k) := by
  rw [pair_pow,sum_eq_single_of_mem (m-k) (by simp)]
  · simp [atom, Nat.choose_symm hk, show m-(m-k) = k by omega,
      show (m:ℤ)+1-k-↑(m-k) = 1 by omega]
  · intro l _ hl
    simp [atom,show (m:ℤ)+1-k-l ≠ 1 by omega]

theorem central (q s : ℝ) (m : ℕ) :
    runs q s (2*m) atom (m+1) (m+1) = tie m (u q) s := by
  rw [splitFirst,pair_pow]
  unfold tie
  congr 1
  refine sum_congr rfl fun k hk => ?_
  have h : k ≤ m := by simpa using hk
  rw [show (m:ℤ)+1-m*1 = 1 by omega, inner _ _ m k h]
  rw [show (u q-s)^2+s = aa q s*bb q s from (factor q s).symm]
  change _ = _ * _ * (cc q s ^ 2) ^ (m-k)
  rw [mul_pow,← pow_mul, mul_comm 2 (m-k),pow_mul]
  ring

theorem pairedCurve (q : ℝ) (m : ℕ) :
    Curve m (u q) (covariance q m) :=
  curveFromTie q m fun s => central q s m

theorem noCommuting {V J : Type*} [Fintype V] [DecidableEq V] [Fintype J]
    {m : ℕ} (hm : 0 < m) {a q b : ℝ} (ha : 0 < a) (hqa : a ≤ u q) (hqb : u q < u b)
    (H : V → V → ℝ) (X : ℕ → V) (r : ℕ)
    (step : ∀ k, k < r → H (X k) (X (k+1)) ≠ 0)
    (lo : energy H (X 0) = covariance q m a) (hi : energy H (X r) = covariance b m a)
    (T : J → Equiv.Perm V) (w : J → ℝ) : ¬ Moves H T w :=
  obstruction hm ha hqa hqb (pairedCurve q m) (pairedCurve b m) H X r step lo hi T w

#print axioms central
#print axioms pairedCurve
#print axioms noCommuting
end Pin489

namespace Pin489
open Finset

/-- Column index relative to a constant input string. True denotes a flipped site. -/
abbrev Mask (n : ℕ) := Fin n → Bool
def noneFlipped (n : ℕ) : Mask n := fun _ => false

/-- Row of the threshold effect in a real phase convention. At an unflipped site the
two entries are 1-q,q. At a flipped site they are -z,z. -/
def entry (q z : ℝ) : (n : ℕ) → ℤ → Mask n → ℝ
| 0, i, _ => if i ≤ 0 then 1 else 0
| n+1, i, w =>
  let tail := fun j : Fin n => w j.succ
  let f := entry q z n i tail
  let g := entry q z n (i-1) tail
  if w 0 then z*(g-f) else (1-q)*f+q*g

def gramRow (q z : ℝ) (n : ℕ) : Grid :=
  fun i j => ∑ w : Mask n, entry q z n i w * entry q z n j w

theorem splitMask (n : ℕ) (f : Mask (n+1) → ℝ) :
    ∑ w, f w =
    ∑ w : Mask n, (f (Fin.cons false w) + f (Fin.cons true w)) := by
  let e := Fin.consEquiv (fun _ : Fin (n+1) => Bool)
  rw [← Equiv.sum_comp e f, Fintype.sum_prod_type, Fintype.sum_bool, sum_add_distrib, add_comm]
  rfl

theorem gramSuccessor (q z : ℝ) (n : ℕ) :
    gramRow q z (n+1) = advance q (z^2) (gramRow q z n) := by
  funext i j
  unfold advance gramRow
  rw [splitMask]
  simp only [mul_sum, ← sum_add_distrib]
  refine sum_congr rfl fun w _ => ?_
  simp only [entry,Fin.cons_zero,Fin.cons_succ, Bool.false_eq_true, ↓reduceIte,
    aa,bb,cc,u]
  ring

theorem gramAll (q z : ℝ) (n : ℕ) : gramRow q z n = runs q (z^2) n threshold := by
  induction n with
  | zero =>
    funext i j
    simp [gramRow,Mask,entry,runs,threshold]
    split_ifs <;> simp_all
  | succ n ih => rw [gramSuccessor,ih,runs]

theorem unflipped (q z : ℝ) (n : ℕ) (i j : ℤ) :
    entry q z n i (noneFlipped n) * entry q z n j (noneFlipped n) =
      runs q 0 n threshold i j := by
  induction n generalizing i j with
  | zero =>
    simp [entry,threshold,runs]
    split_ifs <;> simp_all
  | succ n ih =>
    have h (k : ℤ) : entry q z (n+1) k (noneFlipped _) =
        (1-q)*entry q z n k (noneFlipped n) + q*entry q z n (k-1) (noneFlipped n) := by
      simp [entry,noneFlipped]
      rfl
    rw [h,h,runs]
    simp only [advance,← ih,aa,bb,cc,u]
    ring

def offEnergy (q z : ℝ) (n : ℕ) (i : ℤ) : ℝ :=
  ∑ w : Mask n, if w = noneFlipped n then 0 else (entry q z n i w)^2

theorem fullCovariance (q z : ℝ) (m : ℕ) :
    offEnergy q z (2*m+1) (m+1) = covariance q m (z^2) := by
  unfold covariance offEnergy
  rw [← gramAll, ← unflipped q z]
  unfold gramRow
  set n := 2*m+1
  set i : ℤ := ↑m+1
  let f := fun w => entry q z n i w * entry q z n i w
  have e : ∑ w : Mask n, (if w = noneFlipped n then f w else 0) = f (noneFlipped n) := by simp
  change _ = (∑ w, f w)-f (noneFlipped n)
  rw [← e, ← sum_sub_distrib]
  exact sum_congr rfl fun w _ => by by_cases h : w = noneFlipped n <;> simp [h,f,pow_two]

theorem strictRows {m : ℕ} (hm : 0 < m) {q b z : ℝ} (hz : z ≠ 0)
    (h : z^2 ≤ u q) (hv : u q < u b) :
    offEnergy q z (2*m+1) (m+1) < offEnergy b z (2*m+1) (m+1) := by
  rw [fullCovariance, fullCovariance]
  exact curve_lt hm (sq_pos_of_ne_zero hz) h hv (pairedCurve q m) (pairedCurve b m)

#print axioms fullCovariance
#print axioms strictRows
end Pin489

namespace Pin489
open Finset

/-- Full threshold matrix for a real qubit, with entries q,b on the diagonal
and z on the two off-diagonals, defined by expanding the first factor. -/
def H (q b z : ℝ) : (n : ℕ) → ℤ → Mask n → Mask n → ℝ
| 0, i, _, _ => if i ≤ 0 then 1 else 0
| n+1, i, x, y =>
  let f := H q b z n i (fun j => x j.succ) (fun j => y j.succ)
  let g := H q b z n (i-1) (fun j => x j.succ) (fun j => y j.succ)
  let p := if x 0 then b else q
  if x 0 = y 0 then (1-p)*f+p*g else z*(g-f)

def word (n k : ℕ) : Mask n := fun j => decide (j.val < k)

theorem firstEntry (q b z : ℝ) (n : ℕ) (i : ℤ) (w : Mask n) :
    H q b z n i (word n 0) w = entry q z n i w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hx : (fun j : Fin n => word (n+1) 0 j.succ) = word n 0 := by
      funext j; simp [word]
    rw [H,entry]
    simp only [hx,ih,show word (n+1) 0 0 = false by simp [word]]
    cases w 0 <;> simp

def invMask (n : ℕ) : Equiv.Perm (Mask n) where
  toFun w j := !(w j)
  invFun w j := !(w j)
  left_inv _ := by funext j; simp
  right_inv _ := by funext j; simp

theorem lastEntry (q b z : ℝ) (n : ℕ) (i : ℤ) (w : Mask n) :
    H q b z n i (word n n) (invMask n w) = entry b z n i w := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have hx : (fun j : Fin n => word (n+1) (n+1) j.succ) = word n n := by
      funext j; simp [word]
    have hy : (fun j : Fin n => invMask (n+1) w j.succ) =
        invMask n (fun j => w j.succ) := rfl
    rw [H,entry]
    simp only [hx,hy,ih,show word (n+1) (n+1) 0 = true by simp [word],
      show invMask (n+1) w 0 = !(w 0) by rfl]
    cases w 0 <;> simp

theorem endpointEnergy (q b z : ℝ) (n : ℕ) (i : ℤ) :
    energy (H q b z n i) (word n 0) = offEnergy q z n i ∧
    energy (H q b z n i) (word n n) = offEnergy b z n i := by
  unfold energy offEnergy
  constructor
  · refine sum_congr rfl fun w _ => ?_
    have h : word n 0 = noneFlipped n := by funext j; simp [word,noneFlipped]
    rw [off,firstEntry,h]
    split_ifs <;> first | rfl | (norm_num; done) | grind
  · rw [← Equiv.sum_comp (invMask n) (fun y => off (H q b z n i) (word n n) y ^ 2)]
    refine sum_congr rfl fun w _ => ?_
    have h : word n n = invMask n (noneFlipped n) := by
      funext j
      change decide (j.val < n) = true
      simp
    rw [off,lastEntry,h]
    simp only [Equiv.apply_eq_iff_eq]
    split_ifs <;> first | rfl | (norm_num; done) | grind

def Live (n : ℕ) (v : ℤ → ℝ) := (∀ i, 0 ≤ v i) ∧
    (∀ i : ℤ, 1 ≤ i → i ≤ (n:ℤ)+1 → 0 < v i)

theorem liveMix {n : ℕ} {v : ℤ → ℝ} (h : Live n v) {p : ℝ} (hp : 0 < p) (hp' : p < 1) :
    Live (n+1) (fun i => (1-p)*v i+p*v (i-1)) := by
  have hh := sub_pos.mpr hp'
  constructor
  · exact fun i => add_nonneg (mul_nonneg hh.le (h.1 i)) (mul_nonneg hp.le (h.1 _))
  intro i hi hj
  by_cases e : i ≤ (n:ℤ)+1
  · exact add_pos_of_pos_of_nonneg (mul_pos hh (h.2 i hi e)) (mul_nonneg hp.le (h.1 _))
  · exact add_pos_of_nonneg_of_pos (mul_nonneg hh.le (h.1 i))
      (mul_pos hp (h.2 _ (by omega) (by omega)))

variable {q b z : ℝ}
theorem exactCount (hq : 0 < q) (hq' : q < 1) (hb : 0 < b) (hb' : b < 1)
    (z : ℝ) (n : ℕ) (x : Mask n) :
    Live n (fun i => H q b z n (i-1) x x - H q b z n i x x) := by
  induction n with
  | zero =>
    constructor
    · intro i
      simp only [H]
      split_ifs <;> first | omega | norm_num
    · intro i hi hj
      have : i = 1 := by omega
      subst i
      norm_num [H]
  | succ n ih =>
    let v := fun j : Fin n => x j.succ
    let p := if x 0 then b else q
    have h : 0 < p ∧ p < 1 := by unfold p; split <;> constructor <;> assumption
    convert liveMix (ih v) h.1 h.2 using 1
    funext i
    simp only [H,↓reduceIte,p,v]
    ring

theorem liveEdge (hq : 0 < q) (hq' : q < 1) (hb : 0 < b) (hb' : b < 1)
    (hz : 0 < z) (n k : ℕ) (hk : k < n+1) :
    Live n (fun i => H q b z (n+1) i (word (n+1) k) (word (n+1) (k+1))) := by
  induction k generalizing n with
  | zero =>
    have t : (fun j : Fin n => word (n+1) 1 j.succ) =
        (fun j : Fin n => word (n+1) 0 j.succ) := by funext j; simp [word]
    have h := exactCount hq hq' hb hb' z n (fun j : Fin n => word (n+1) 0 j.succ)
    simp only [H,t,show word (n+1) 1 0 = true by simp [word],
      show word (n+1) 0 0 = false by simp [word],Bool.false_eq_true,↓reduceIte]
    exact ⟨fun i => mul_nonneg hz.le (h.1 i),fun i e f => mul_pos hz (h.2 i e f)⟩
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      have ht (l : ℕ) : word (n+2) (l+1) 0 = true := by simp [word]
      simp only [H,ht,↓reduceIte]
      exact liveMix (ih n (by omega)) hb hb'

theorem matrixObstruction {J : Type*} [Fintype J] (m : ℕ) (hm : 0 < m)
    (hq : 0 < q) (hq' : q < 1) (hb : 0 < b) (hb' : b < 1) (hz : 0 < z)
    (hqz : z^2 ≤ u q) (hbz : z^2 ≤ u b) (h : u q ≠ u b)
    (T : J → Equiv.Perm (Mask (2*m+1))) (w : J → ℝ) :
    ¬ Moves (H q b z (2*m+1) (m+1)) T w := by
  intro ho
  have hpath := ho.walk (word (2*m+1)) (2*m+1) fun k hk =>
    ((liveEdge hq hq' hb hb' hz (2*m) k hk).2 (m+1) (by omega) (by omega)).ne'
  obtain ⟨h₁,h₂⟩ := endpointEnergy q b z (2*m+1) (m+1)
  rw [h₁,h₂] at hpath
  rcases h.lt_or_gt with lt | gt
  · exact (strictRows hm hz.ne' hqz lt).ne hpath
  · exact (strictRows hm hz.ne' hbz gt).ne hpath.symm

#print axioms matrixObstruction
end Pin489
