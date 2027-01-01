import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.ProdL2
import Mathlib.Analysis.Normed.Operator.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NoncommRing

namespace Weights
open Finset
open scoped InnerProductSpace
variable {J : Type*} [Fintype J]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def evaluate (M : J → J → ℝ) (z : J → ℝ) (i : J) :=
  ∑ j, M i j*z j
noncomputable def quadratic (M : J → J → ℝ) (v : J → E) :=
  ∑ i, ∑ j, M i j*⟪v i,v j⟫_ℝ
noncomputable def value (M : J → J → ℝ) (z : J → ℝ) :=
  ∑ i, z i*evaluate M z i

theorem young (x y : E) (a b : ℝ) (pa : 0<a) (pb : 0<b) :
    2*⟪x,y⟫_ℝ ≤ b/a*‖x‖^2+a/b*‖y‖^2 := by
  have h := sq_nonneg ‖b • x-a • y‖
  rw [norm_sub_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_of_nonneg pa.le,Real.norm_of_nonneg pb.le] at h
  field_simp
  linarith

omit [InnerProductSpace ℝ E] in
theorem sum_forward (M : J → J → ℝ) (z : J → ℝ) (v : J → E) :
    (∑ i, ∑ j, M i j*(z j/z i*‖v i‖^2))=
      ∑ i, evaluate M z i / z i * ‖v i‖^2 := by
  apply sum_congr rfl
  intro i _
  unfold evaluate
  rw [sum_div,sum_mul]
  exact sum_congr rfl (fun j _ => by ring)

theorem schur (M : J → J → ℝ) (sym : ∀ i j, M i j=M j i) (nn : ∀ i j, 0≤M i j)
    (z : J → ℝ) (p : ∀ i, 0<z i) (v : J → E) :
    quadratic M v ≤ ∑ i, evaluate M z i / z i * ‖v i‖^2 := by
  let F := fun i j => M i j*(z j/z i*‖v i‖^2)
  have h : ∀ i j, 2*(M i j*⟪v i,v j⟫_ℝ) ≤ F i j+F j i := by
    intro i j
    unfold F
    rw [sym j i]
    linarith [mul_le_mul_of_nonneg_left (young (v i) (v j) (z i) (z j) (p i) (p j)) (nn i j)]
  have t := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  simp only [← mul_sum,sum_add_distrib] at t
  have eq : (∑ i, ∑ j, F j i) = ∑ i, ∑ j, F i j := sum_comm
  rw [eq,show (∑ i, ∑ j, F i j) = _ from sum_forward M z v] at t
  unfold quadratic
  linarith

theorem dominate (M : J → J → ℝ) (sym : ∀ i j, M i j=M j i) (nn : ∀ i j, 0≤M i j)
    (z d : J → ℝ) (p : ∀ i, 0<z i) (cap : ∀ i, evaluate M z i≤d i*z i)
    (v : J → E) : quadratic M v≤∑ i,d i*‖v i‖^2 := by
  apply (schur M sym nn z p v).trans
  exact sum_le_sum (fun i _ => mul_le_mul_of_nonneg_right ((div_le_iff₀ (p i)).mpr (cap i))
    (sq_nonneg _))

#print axioms young
#print axioms sum_forward
#print axioms schur
#print axioms dominate
end Weights


namespace Weights
open Finset
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E]

noncomputable def funds (b a : K → ℝ) := ∑ k, b k*a k
noncomputable def law (b a : K → ℝ) (k : K) := b k*a k / funds b a
noncomputable def charge (π : J → K) (b p : K → ℝ) (v : J → E) :=
  ∑ k, p k*((∑ i with π i=k, ‖v i‖^2)/b k)

omit [DecidableEq K] in
theorem normalized (b a : K → ℝ) (b0 : ∀ k, 0<b k) (a0 : ∀ k, 0≤a k)
    (f0 : 0<funds b a) : (∀ k, 0≤law b a k) ∧ ∑ k,law b a k=1 := by
  refine ⟨fun k => div_nonneg (mul_nonneg (b0 k).le (a0 k)) f0.le,?_⟩
  rw [show (∑ k, law b a k)=(∑ k,b k*a k)/funds b a by simp only [law,sum_div]]
  exact div_self f0.ne'

theorem regroup (π : J → K) (b a : K → ℝ) (b0 : ∀ k, 0<b k)
    (f0 : 0<funds b a) (v : J → E) :
    funds b a*charge π b (law b a) v=∑ i,a (π i)*‖v i‖^2 := by
  unfold charge law
  rw [mul_sum,← sum_fiberwise univ π]
  apply sum_congr rfl
  intro k _
  have h : ∀ i∈univ.filter (fun i => π i=k), a (π i)*‖v i‖^2=a k*‖v i‖^2 :=
    fun i hi => by rw [(mem_filter.mp hi).2]
  rw [sum_congr rfl h,← mul_sum]
  have bk := b0 k
  field_simp

theorem feasible (π : J → K) (b p : K → ℝ) (b0 : ∀ k, 0<b k)
    (p0 : ∀ k, 0≤p k) (norm : (∑ k, p k)=1)
    (v : J → E) (v0 : ∀ k, (∑ i with π i=k, ‖v i‖^2)≤b k) :
    charge π b p v ≤ 1 := by
  unfold charge
  rw [← norm]
  exact sum_le_sum (fun k _ => mul_le_of_le_one_right (p0 k)
    ((div_le_one (b0 k)).mpr (v0 k)))

variable [InnerProductSpace ℝ E]

theorem price_lower (M : J → J → ℝ) (π : J → K) (b a : K → ℝ) (z : J → ℝ)
    (sym : ∀ i j,M i j=M j i) (nn : ∀ i j,0≤M i j)
    (b0 : ∀ k, 0<b k) (f0 : 0<funds b a) (pos : ∀ i, 0<z i)
    (cap : ∀ i, evaluate M z i≤a (π i)*z i) (v : J → E) :
    quadratic M v ≤ funds b a*charge π b (law b a) v := by
  rw [regroup π b a b0 f0]
  exact dominate M sym nn z (a ∘ π) pos cap v

theorem real_value (M : J → J → ℝ) (z : J → ℝ) :
    quadratic M z=value M z := by
  unfold quadratic value evaluate
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  exact sum_congr rfl (fun j _ => by rw [Real.inner_apply]; ring)

theorem price_upper (M : J → J → ℝ) (π : J → K) (b p : K → ℝ) (b0 : ∀ k, 0<b k)
    (p0 : ∀ k, 0≤p k) (norm : (∑ k, p k)=1) (z : J → ℝ)
    (v0 : ∀ k, (∑ i with π i=k, z i^2)≤b k) :
    quadratic M z=value M z ∧ charge π b p z ≤ 1 := by
  refine ⟨real_value M z,feasible π b p b0 p0 norm z ?_⟩
  intro k
  simpa only [Real.norm_eq_abs,sq_abs] using v0 k

#print axioms normalized
#print axioms regroup
#print axioms feasible
#print axioms price_lower
#print axioms real_value
#print axioms price_upper
end Weights

namespace Weights
open Finset
variable {J K : Type*} [Fintype J] [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def asReal {I : Type*} (z : I → ℕ) (i : I) : ℝ := ↑(z i)
def table {I : Type*} (M : I → I → ℕ) (i j : I) : ℝ := ↑(M i j)
def mz (M : J → J → ℕ) (z : J → ℕ) (i : J) := ∑ j,M i j*z j
def lowerCost (b a : K → ℕ) := ∑ k, b k*a k
def testMass (M : J → J → ℕ) (z : J → ℕ) := ∑ i, z i*mz M z i

omit [DecidableEq K] in
theorem cast_funds (b a : K → ℕ) : funds (asReal b) (asReal a)=↑(lowerCost b a) := by
  simp only [funds,asReal,lowerCost,Nat.cast_sum,Nat.cast_mul]

theorem cast_image (M : J → J → ℕ) (z : J → ℕ) (i : J) :
    evaluate (table M) (asReal z) i=↑(mz M z i) := by
  simp only [evaluate,asReal,table,mz,Nat.cast_sum,Nat.cast_mul]

theorem cast_mass (M : J → J → ℕ) (z : J → ℕ) :
    quadratic (table M) (asReal z)=↑(testMass M z) := by
  rw [real_value]
  simp only [value,cast_image,testMass,Nat.cast_sum,Nat.cast_mul,asReal]

structure Certificate (M : J → J → ℕ) (π : J → K) (b : K → ℕ) (z : J → ℕ) (a : K → ℕ)
    (p u l h d : ℕ) : Prop where
  sym : ∀ i j,M i j=M j i
  bp : ∀ i, 0<b i
  zp : ∀ i, 0<z i
  good : 0<p ∧ 0<u ∧ 0<lowerCost b a ∧ 0<testMass M z
  sl : ∀ i, p*mz M z i≤a (π i)*z i
  sq : ∀ k, (∑ i with π i=k, z i^2)≤b k*u^2
  floor : 8*l*lowerCost b a ≤ 144*d*p
  ceiling : 144*d*u^2 ≤ 8*h*testMass M z

variable {M : J → J → ℕ} {π : J → K} {b a : K → ℕ} {z : J → ℕ} {p u l h d : ℕ}

theorem certify_law (r : Certificate M π b z a p u l h d) :
    let x := law (asReal b) (asReal a)
    (∀ k,0≤x k) ∧ ∑ k,x k=1 := by
  apply normalized
  · exact fun k => by unfold asReal; exact_mod_cast r.bp k
  · intro k; unfold asReal; positivity
  · rw [cast_funds]; exact_mod_cast r.good.2.2.1

theorem scaled_upper (r : Certificate M π b z a p u l h d)
    (q : K → ℝ) (qn : ∀ k, 0≤q k) (one : (∑ k,q k)=1) :
    0<quadratic (table M) (asReal z) ∧
    144*(d:ℝ)*charge π (asReal b) q (asReal z) ≤ 8*(h:ℝ)*quadratic (table M) (asReal z) := by
  rw [cast_mass]
  refine ⟨by exact_mod_cast r.good.2.2.2,?_⟩
  have y : charge π (asReal b) q (asReal z)≤(u:ℝ)^2 := by
    have v : ∀ k, (∑ i with π i=k, ‖asReal z i‖^2)/asReal b k ≤ (u:ℝ)^2 := by
      intro k
      have e := r.sq k
      rw [div_le_iff₀ (show 0<asReal b k by unfold asReal; exact_mod_cast r.bp k),mul_comm]
      simp only [Real.norm_eq_abs,sq_abs,asReal]
      exact_mod_cast e
    apply (sum_le_sum (s:=univ) (fun k _ => mul_le_mul_of_nonneg_left (v k) (qn k))).trans
    rw [← sum_mul,one,one_mul]
  exact (mul_le_mul_of_nonneg_left y (by positivity : 0≤144*(d:ℝ))).trans
    (by exact_mod_cast r.ceiling)

theorem scaled_lower (r : Certificate M π b z a p u l h d) (v : J → E) :
    8*(l:ℝ)*quadratic (table M) v ≤
      144*(d:ℝ)*charge π (asReal b) (law (asReal b) (asReal a)) v := by
  have p0 : 0<(p:ℝ) := by exact_mod_cast r.good.1
  have bb : ∀ k,0<asReal b k := fun k => by unfold asReal; exact_mod_cast r.bp k
  have ff : 0<funds (asReal b) (asReal a) := by rw [cast_funds]; exact_mod_cast r.good.2.2.1
  have q := law (asReal b) (asReal a)
  have upp := dominate (table M) (fun i j => by unfold table; rw [r.sym i j])
    (fun _ _ => by unfold table; positivity) (asReal z)
    (fun i => asReal a (π i)/(p:ℝ)) (fun i => by unfold asReal; exact_mod_cast r.zp i)
    (fun i => by
      rw [cast_image,div_mul_eq_mul_div,le_div_iff₀ p0,mul_comm]
      unfold asReal
      exact_mod_cast r.sl i) v
  simp_rw [div_mul_eq_mul_div] at upp
  rw [← sum_div,← regroup π _ _ bb ff,cast_funds,le_div_iff₀ p0] at upp
  have w : 0≤charge π (asReal b) (law (asReal b) (asReal a)) v :=
    sum_nonneg (fun k _ => mul_nonneg ((certify_law r).1 k)
      (div_nonneg (sum_nonneg (fun _ _ => sq_nonneg _)) (bb k).le))
  have rate : 8*(l:ℝ)*↑(lowerCost b a) ≤ 144*(d:ℝ)*↑p := by exact_mod_cast r.floor
  apply le_of_mul_le_mul_right _ p0
  linarith [mul_le_mul_of_nonneg_right rate w,mul_le_mul_of_nonneg_left upp
    (show 0≤8*(l:ℝ) by positivity)]

#print axioms cast_funds
#print axioms cast_image
#print axioms cast_mass
#print axioms certify_law
#print axioms scaled_upper
#print axioms scaled_lower
end Weights

namespace Weights
abbrev Nine := Fin 9
def M0 : Nine → Nine → ℕ :=
  ![![288,288,0,288,0,288,0,0,288],
    ![288,576,0,576,0,576,0,0,576],
    ![0,0,864,0,576,0,288,144,0],
    ![288,576,0,864,0,864,0,0,864],
    ![0,0,576,0,576,0,288,144,0],
    ![288,576,0,864,0,1152,0,0,1152],
    ![0,0,288,0,288,0,288,144,0],
    ![0,0,144,0,144,0,144,144,0],
    ![288,576,0,864,0,1152,0,0,1296]]
def M1 : Nine → Nine → ℕ :=
  ![![288,288,120,288,120,288,120,0,312],
    ![288,576,240,576,240,576,240,0,624],
    ![120,240,1114,360,826,480,538,156,650],
    ![288,576,360,864,360,864,360,0,936],
    ![120,240,826,360,826,480,538,156,650],
    ![288,576,480,864,480,1152,480,0,1248],
    ![120,240,538,360,538,480,538,156,650],
    ![0,0,156,0,156,0,156,144,60],
    ![312,624,650,936,650,1248,650,60,1546]]
def stepClass : Nine → Fin 5 := ![0,1,1,2,2,3,3,4,4]
def stepSize : Fin 5 → ℕ := ![54600,131040,241920,94080,8400]
def step0z : Nine → ℕ := ![23366642891095845221324,36199447509596054607019,16016,49185363676606072239459,14872,30672463220289302353589,5632,1249,9165151389911680013175]
def step0w : Fin 5 → ℕ := ![183139922929650972996036,217842303782287085741937,212454113067106562419052,378090146633512811449677,1279731648458669374189140]
theorem step0cert : Certificate M0 stepClass stepSize step0z step0w
    (10^20) (10^20) 1320976225466841246 1320976225466841247 (10^26) := by
  constructor <;> decide +kernel
#print axioms step0cert
def step1z : Nine → ℕ := ![23366642891095845221324,21444772539920456972826,29163705709512868979459,36397403791758578306728,33082155268659239312953,25929089781164481857921,16385429598283703294336,774698644405991844090,9132351395470693264230]
def step1w : Fin 5 → ℕ := ![184625435920602118772310,370961917617297567342543,301634200956879562274941,499591946925794626051241,1668517056507945541500477]
theorem step1cert : Certificate M1 stepClass stepSize step1z step1w
    (10^20) (10^20) 934191899866632970 934191899866632971 (10^26) := by
  constructor <;> decide +kernel
#print axioms step1cert
def splitClass : Nine → Fin 7 := ![0,1,2,3,3,4,4,5,6]
def splitSize : Fin 7 → ℕ := ![54600,65520,65520,241920,94080,4200,4200]
def split0z : Nine → ℕ := ![23366642891095845221324,25596874809241850101063,25596874809241850101063,47723086776734648822865,11904074449542665170253,30448115415825855642540,3703007915809508762316,6480740698407860230965,6480740698407860230965]
def split0w : Fin 7 → ℕ := ![164684558366576112903840,274380808873584927191510,120999691912634560656899,198253461984106066523441,345664028213551096295236,105953884181775784687657,1638414710036330729983590]
theorem split0cert : Certificate M0 splitClass splitSize split0z split0w
    (10^20) (10^20) 1466932831732870621 1466932831732870622 (10^26) := by
  constructor <;> decide +kernel
#print axioms split0cert
def split1z : Nine → ℕ := ![23366642891095845221324,25596874809241850101063,25596874809241850101063,36707487250235709672101,32737751599243690546125,25951823260355616441255,16349399666754286740906,6480740698407860230965,6480740698407860230965]
def split1w : Fin 7 → ℕ := ![184585560504779973586016,310714901500427586738739,407059743952361311245596,295752360450683785119999,489451003331469940250249,200174328428225367047382,2298527581967257767492833]
theorem split1cert : Certificate M1 splitClass splitSize split1z split1w
    (10^20) (10^20) 971935493139834352 971935493139834353 (10^26) := by
  constructor <;> decide +kernel
#print axioms split1cert
end Weights

namespace Weights
open Finset
open scoped InnerProductSpace
variable {J : Type*} [Fintype J]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def matrixCost (U : J → J → ℕ) (m : J → ℕ) (i j : J) :=
  ∑ l, m l*U l i*U l j

noncomputable def recover (U : J → J → ℕ) (v : J → E) (l : J) :=
  ∑ i, (U l i:ℝ) • v i

theorem identity_cost (U : J → J → ℕ) (m : J → ℕ) (v : J → E) :
    (∑ i, (m i:ℝ)*‖recover U v i‖^2)=quadratic (table (matrixCost U m)) v := by
  simp only [quadratic,table,matrixCost,Nat.cast_sum,Nat.cast_mul,
    ← real_inner_self_eq_norm_sq,recover,sum_inner,inner_sum,real_inner_smul_left,
    real_inner_smul_right,mul_sum,sum_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  rw [sum_comm]
  exact sum_congr rfl (fun j _ => sum_congr rfl (fun k _ => by rw [real_inner_comm (v i) (v j)]; ring))

def sizes : Nine → ℕ := ![2,2,2,2,2,2,1,1,1]

def undo (a b : ℕ) : Nine → Nine → ℕ :=
  ![![12,12,a,12,a,12,a,0,b],
    ![0,12,a,12,a,12,a,0,b],
    ![0,0,a,12,a,12,a,0,b],
    ![0,0,12,0,0,0,0,0,0],
    ![0,0,a,0,a,12,a,0,b],
    ![0,0,12,0,12,0,0,0,0],
    ![0,0,a,0,a,0,a,0,b],
    ![0,0,12,0,12,0,12,0,0],
    ![0,0,b,0,b,0,b,12,a]]

theorem read0 : matrixCost (undo 0 12) sizes=M0 := by
  funext i j
  exact (by decide +kernel : ∀ l k, matrixCost (undo 0 12) sizes l k=M0 l k) i j

theorem read1 : matrixCost (undo 5 13) sizes=M1 := by
  funext i j
  exact (by decide +kernel : ∀ l k, matrixCost (undo 5 13) sizes l k=M1 l k) i j

#print axioms identity_cost
#print axioms read0
#print axioms read1
end Weights

namespace Weights
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/- Input coordinates a0,a1,a2,b2,a3,b3,a4,b4,h.
The last two output variables are the passing and rejecting errors.
The forward map is scaled by 13, the inverse by 12. -/
def forward (u v : ℤ) : Nine → Nine → ℤ :=
  ![![13,-13,0,0,0,0,0,0,0],
    ![0,13,-13,0,0,0,0,0,0],
    ![0,0,0,13,0,0,0,0,0],
    ![0,0,13,0,-13,0,0,0,0],
    ![0,0,0,-13,0,13,0,0,0],
    ![0,0,0,0,13,0,-13,0,0],
    ![0,0,0,0,0,-13,0,13,0],
    ![0,0,0,0,0,0,-u,-v,13],
    ![0,0,0,0,0,0,v,-u,0]]

def signed (M : Nine → Nine → ℕ) (i j : Nine) : ℤ := ↑(M i j)
def inversePair (A B : Nine → Nine → ℤ) := ∀ i j,
  (∑ k, A i k*B k j) = if i=j then 156 else 0

theorem invert_0 : inversePair (forward 0 13) (signed (undo 0 12)) ∧
    inversePair (signed (undo 0 12)) (forward 0 13) := by
  unfold inversePair
  decide +kernel

theorem invert_1 : inversePair (forward 5 12) (signed (undo 5 13)) ∧
    inversePair (signed (undo 5 13)) (forward 5 12) := by
  unfold inversePair
  decide +kernel

noncomputable def transform (M : Nine → Nine → ℤ) (x : Nine → E) (i : Nine) :=
  ∑ j, (M i j:ℝ) • x j

theorem inverse_identity (A B : Nine → Nine → ℤ) (h : inversePair A B) (x : Nine → E)
    (i : Nine) : transform A (transform B x) i=(156:ℝ) • x i := by
  unfold transform
  simp_rw [smul_sum,smul_smul]
  rw [sum_comm]
  simp_rw [← sum_smul]
  have rule : ∀ j, (∑ k,(A i k:ℝ)*(B k j:ℝ))=if i=j then 156 else 0 := by
    intro j
    exact_mod_cast h i j
  simp_rw [rule]
  rw [sum_eq_single i]
  · simp
  · intro j _ ne; simp [ne.symm]
  · simp

theorem from_natural (M : Nine → Nine → ℕ) (x : Nine → E) :
    transform (signed M) x=recover M x := by
  funext i
  simp only [signed,transform,recover,Int.cast_natCast]

noncomputable def differences (A : Nine → Nine → ℤ) (x : Nine → E) (j : Nine) :=
  (13:ℝ)⁻¹ • transform A x j

theorem recover_id (A : Nine → Nine → ℤ) (B : Nine → Nine → ℕ)
    (h : inversePair (signed B) A) (x : Nine → E) (i : Nine) :
    recover B (differences A x) i=(12:ℝ) • x i := by
  have r := inverse_identity _ _ h x i
  rw [← from_natural]
  simp only [transform,differences,smul_comm _ (13:ℝ)⁻¹,← smul_sum]
  change (13:ℝ)⁻¹ • transform (signed B) (transform A x) i=_
  rw [r,smul_smul]
  norm_num

theorem realize (A : Nine → Nine → ℤ) (B : Nine → Nine → ℕ)
    (h : inversePair A (signed B)) (z : Nine → E) (i : Nine) :
    differences A (fun j => (12:ℝ)⁻¹ • recover B z j) i=z i := by
  have r := inverse_identity _ _ h z i
  rw [differences,← from_natural]
  simp only [transform,smul_comm _ (12:ℝ)⁻¹,← smul_sum]
  change (12:ℝ)⁻¹ • (13:ℝ)⁻¹ • transform A (transform (signed B) z) i=_
  rw [r,smul_smul,smul_smul]
  norm_num

#print axioms invert_0
#print axioms invert_1
#print axioms inverse_identity
#print axioms from_natural
#print axioms recover_id
#print axioms realize
end Weights

namespace Weights
open Finset
variable {K : Type*} [Fintype K] [DecidableEq K]
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {M U : Nine → Nine → ℕ} {A : Nine → Nine → ℤ}
variable {π : Nine → K} {b a : K → ℕ} {z : Nine → ℕ} {p u l h d : ℕ}

noncomputable def clockNorm {F : Type*} [NormedAddCommGroup F] (x : Nine → F) :=
  ∑ i, (sizes i:ℝ)*‖x i‖^2

theorem clock_eq (g : matrixCost U sizes=M) (r : inversePair (signed U) A) (x : Nine → E) :
    quadratic (table M) (differences A x)=144*clockNorm x := by
  rw [← g,← identity_cost,clockNorm,mul_sum]
  refine sum_congr rfl (fun i _ => ?_)
  rw [recover_id A U r x,norm_smul,Real.norm_of_nonneg (by norm_num)]
  ring

def pricing (q : K → ℝ) := (∀ k,0≤q k) ∧ (∑ k,q k)=1

def Interval (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (A : Nine → Nine → ℤ) (π : Nine → K) (b : K → ℕ) (l h d : ℕ) :=
  (∃ q, pricing q ∧ ∀ x : Nine → E, 8*(l:ℝ)*clockNorm x ≤
      (d:ℝ)*charge π (asReal b) q (differences A x)) ∧
  (∃ x : Nine → ℝ, 0<clockNorm x ∧ ∀ q, pricing q →
      (d:ℝ)*charge π (asReal b) q (differences A x)≤8*(h:ℝ)*clockNorm x)

theorem price_interval (r : Certificate M π b z a p u l h d) (g : matrixCost U sizes=M)
    (iv : inversePair (signed U) A) (rev : inversePair A (signed U)) :
    Interval E A π b l h d := by
  constructor
  · refine ⟨_,certify_law r,?_⟩
    intro x
    have t := scaled_lower r (differences A x)
    rw [clock_eq g iv] at t
    linarith
  · let x := fun i => (12:ℝ)⁻¹ • recover U (asReal z) i
    have m : differences A x = asReal z := funext (realize A U rev _)
    have e := clock_eq g iv x
    rw [m] at e
    refine ⟨x,?_,?_⟩
    · have h0 := (scaled_upper r _ (certify_law r).1 (certify_law r).2).1
      linarith
    · intro q hq
      rw [m]
      have t := (scaled_upper r q hq.1 hq.2).2
      rw [e] at t
      linarith

theorem tied_NO : Interval E (forward 0 13) stepClass stepSize
    1320976225466841246 1320976225466841247 (10^26) :=
  price_interval step0cert read0 invert_0.2 invert_0.1

theorem tied_NO2 : Interval E (forward 5 12) stepClass stepSize
    934191899866632970 934191899866632971 (10^26) :=
  price_interval step1cert read1 invert_1.2 invert_1.1

theorem split_NO : Interval E (forward 0 13) splitClass splitSize
    1466932831732870621 1466932831732870622 (10^26) :=
  price_interval split0cert read0 invert_0.2 invert_0.1

theorem split_NO2 : Interval E (forward 5 12) splitClass splitSize
    971935493139834352 971935493139834353 (10^26) :=
  price_interval split1cert read1 invert_1.2 invert_1.1

#print axioms clock_eq
#print axioms price_interval
#print axioms tied_NO
#print axioms tied_NO2
#print axioms split_NO
#print axioms split_NO2
end Weights

namespace Weights
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
abbrev Operator (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] := E →L[ℝ] E

structure Orthogonal (P : Operator E) : Prop where
  sym : ∀ x y, ⟪P x,y⟫_ℝ=⟪x,P y⟫_ℝ
  proj : ∀ x, P (P x)=P x

variable {P : Operator E}

theorem split_inner (p : Orthogonal P) (x : E) : ⟪P x,x⟫_ℝ=‖P x‖^2 := by
  rw [← real_inner_self_eq_norm_sq,← p.proj x,p.sym (P x) x,p.proj x]

theorem split_square (p : Orthogonal P) (x : E) : ‖x-P x‖^2+‖P x‖^2=‖x‖^2 := by
  rw [norm_sub_sq_real,real_inner_comm (P x) x,split_inner p x]
  ring

theorem projection_shrinks (p : Orthogonal P) (x : E) : ‖P x‖≤‖x‖ := by
  apply le_of_sq_le_sq _ (norm_nonneg _)
  linarith [sq_nonneg ‖x-P x‖,split_square p x]

theorem residual_zero (p : Orthogonal P) (x : E) : P (x-P x)=0 := by
  rw [map_sub,p.proj,sub_self]

theorem norm_orthogonal {J : Type*} [Fintype J] (x : J → E)
    (h : ∀ i j, i≠j → ⟪x i,x j⟫_ℝ=0) :
    ‖∑ i,x i‖^2=∑ i,‖x i‖^2 := by
  classical
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply sum_congr rfl
  intro i _
  rw [inner_sum,sum_eq_single i,real_inner_self_eq_norm_sq]
  · exact fun j _ e => h i j (Ne.symm e)
  · simp

variable {J : Type*}
structure Family (P : Operator E) (R : J → Operator E) : Prop where
  ground : Orthogonal P
  part : ∀ j, Orthogonal (R j)
  same : ∀ i x, R i (P x)=P x
  distinct : ∀ i j, i≠j → ∀ x, R i (R j x)=P x

variable [Fintype J] {R : J → Operator E}

theorem distinct_cost (h : Family P R) (x : E) (off : P x=0) :
    (∑ j,‖R j x‖^2)≤‖x‖^2 := by
  have o : ∀ i j, i≠j → ⟪R i x,R j x⟫_ℝ=0 := by
    intro i j e
    rw [(h.part i).sym,h.distinct i j e,off,inner_zero_right]
  have s := sq_nonneg ‖x-∑ j,R j x‖
  rw [norm_sub_sq_real,real_inner_comm (∑ j,R j x) x,sum_inner,
    norm_orthogonal (fun j => R j x) o] at s
  simp_rw [fun j => split_inner (h.part j) x] at s
  linarith

#print axioms split_inner
#print axioms split_square
#print axioms projection_shrinks
#print axioms residual_zero
#print axioms norm_orthogonal
#print axioms distinct_cost
end Weights

namespace Weights
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem young_stack (a b : ℝ) (u w : E) :
    a*b*‖u‖^2 ≤ (a+b)*(b*‖u+w‖^2+a*‖w‖^2) := by
  have h := sq_nonneg ‖b • u+(a+b) • w‖
  rw [norm_add_sq_real,norm_smul,norm_smul,real_inner_smul_left,real_inner_smul_right,
    Real.norm_eq_abs,Real.norm_eq_abs,mul_pow,mul_pow,sq_abs,sq_abs] at h
  rw [norm_add_sq_real]
  linarith

variable {J : Type*} [Fintype J] {P : Operator E} {R U : J → Operator E}
variable {b d g L : ℝ}

/- P selects all copies passing. R i selects all except possibly i.
U i represents the square root of one priced contribution before taking
the average over copies. It can act arbitrarily within copy i. -/
structure Single (P : Operator E) (R U : J → Operator E) (b d L : ℝ) : Prop where
  family : Family P R
  support : ∀ j x, U j (R j x)=R j (U j x)
  bound : ∀ j x, ‖U j x‖^2≤b*‖x‖^2
  base : ∀ x, L*d*‖P x‖^2≤∑ j,‖U j (P x)‖^2

theorem singly (s : Single P R U b d L) (x : E) (j : J) (a : ℝ) (pa : 0≤a) (pb : 0≤b) :
    a*b*‖U j (P x)‖^2≤
      (a+b)*(b*‖U j x‖^2+a*(b*‖R j (x-P x)‖^2)) := by
  have k : ‖R j (U j (x-P x))‖^2 ≤ b*‖R j (x-P x)‖^2 := by
    rw [← s.support]
    exact s.bound j _
  have rx := projection_shrinks (s.family.part j) (U j x)
  have w := pow_le_pow_left₀ (norm_nonneg _) rx 2
  have l := young_stack a b (U j (P x)) (U j (R j (x-P x)))
  rw [show U j (P x)+U j (R j (x-P x))=R j (U j x) by
    rw [map_sub,s.family.same,map_sub,← add_sub_assoc,add_sub_cancel_left,s.support],s.support] at l
  exact l.trans (mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_left w pb) (mul_le_mul_of_nonneg_left k pa)) (add_nonneg pa pb))

theorem stacked (s : Single P R U b d L) (x : E) (a : ℝ) (pa : 0≤a) (pb : 0<b) :
    a*(L*d*‖P x‖^2)≤(a+b)*((∑ j, ‖U j x‖^2)+a*‖x-P x‖^2) := by
  have e := sum_le_sum (s:=univ) (fun i _ => singly s x i a pa pb.le)
  rw [← mul_sum,← mul_sum,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum] at e
  have h := distinct_cost s.family (x-P x) (residual_zero s.family.ground x)
  have k := (mul_le_mul_of_nonneg_left (s.base x) (show 0≤a*b by positivity)).trans e
  apply le_of_mul_le_mul_left _ pb
  have j := mul_le_mul_of_nonneg_left h (show 0≤(a+b)*a*b by positivity)
  linarith

#print axioms young_stack
#print axioms singly
#print axioms stacked
end Weights

namespace Weights
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] {P : Operator E} {R U : J → Operator E}
variable {b d g L : ℝ}

theorem enclosure (s : Single P R U b d L) (x : E) (hx : ‖x‖=1)
    (old cost : ℝ) (op : g*‖x-P x‖^2≤old) (paid : (∑ j, ‖U j x‖^2)≤L*cost)
    (pl : 0<L) (pb : 0<b) (pd : 0≤d) (gap : d<g) :
    L*(g-d)*d / (L*(g-d)+b) ≤ old+cost := by
  let a := L*(g-d)
  have pa : 0<a := mul_pos pl (sub_pos.mpr gap)
  have h := stacked s x a pa.le pb
  have n := split_square s.family.ground x
  rw [hx,one_pow] at n
  have extra := mul_nonneg (mul_nonneg (mul_nonneg pl.le pb.le) pd)
    (sq_nonneg ‖x-P x‖)
  rw [div_le_iff₀ (show 0<a+b by positivity)]
  apply le_of_mul_le_mul_left _ pl
  have aa : L*(g-d)=a := rfl
  have k : (∑ j, ‖U j x‖^2)+a*‖x-P x‖^2≤
      L*(old+cost)-L*d*‖x-P x‖^2 := by
    unfold a
    linarith [mul_le_mul_of_nonneg_left op pl.le]
  have w := h.trans (mul_le_mul_of_nonneg_left k (add_pos pa pb).le)
  have r := congrArg (fun y => a*L*d*y) n
  change a*(L*d*‖P x‖^2)≤_ at w
  change L*(a*d)≤L*((old+cost)*(a+b))
  linarith

theorem compare_prices (d e L g b : ℝ) (gd : d<g) (pl : 0<L) (pb : 0<b)
    (better : b*e < L*(g-d)*(d-e)) :
    e < L*(g-d)*d / (L*(g-d)+b) := by
  rw [lt_div_iff₀ (add_pos (mul_pos pl (sub_pos.mpr gd)) pb)]
  linarith

#print axioms enclosure
#print axioms compare_prices
end Weights

namespace Weights
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J] {R : Operator E} {u a : ℝ}

noncomputable def filtered (R : Operator E) (a : ℝ) (x : E) := x-a • R x

theorem filter_norm (r : Orthogonal R) (a : ℝ) (x : E) (hx : ‖x‖=1) :
    ‖filtered R a x‖^2=1-(2*a-a^2)*‖R x‖^2 := by
  rw [filtered,norm_sub_sq_real,hx,real_inner_smul_right,
    real_inner_comm (R x) x,split_inner r,norm_smul,Real.norm_eq_abs,mul_pow,sq_abs]
  ring

theorem norm_cap (r : Orthogonal R) (x : E) (hx : ‖x‖=1) (prob : ‖R x‖^2≤u)
    (small : u≤1/2) (pa : 0≤a) (qa : a≤1) :
    1-a≤‖filtered R a x‖^2 ∧ 1/2≤‖filtered R a x‖^2 := by
  rw [filter_norm r a x hx]
  have s : 0≤2*a-a^2 := by nlinarith
  have t := mul_le_mul_of_nonneg_left (prob.trans small) s
  constructor <;> nlinarith [sq_nonneg (1-a)]

theorem filter_loss (r : Orthogonal R) (x : E) (hx : ‖x‖=1) (prob : ‖R x‖^2≤u)
    (small : u≤1/2) (pa : 0≤a) (qa : a≤1) :
    1-⟪x,filtered R a x⟫_ℝ^2/‖filtered R a x‖^2 ≤ 2*a^2*u := by
  have n := (norm_cap r x hx prob small pa qa).2
  have d : 0<‖filtered R a x‖^2 := by linarith
  have z : 0≤u := (sq_nonneg _).trans prob
  have e := mul_le_mul_of_nonneg_left n (show 0≤2*a^2*u by positivity)
  rw [sub_le_iff_le_add',← sub_le_iff_le_add,le_div_iff₀ d]
  have m : ⟪x,filtered R a x⟫_ℝ=1-a*‖R x‖^2 := by
    rw [filtered,inner_sub_right,real_inner_self_eq_norm_sq,hx,one_pow,
      real_inner_smul_right,real_inner_comm (R x) x,split_inner r]
  have l := filter_norm r a x hx
  rw [m]
  linarith [mul_le_mul_of_nonneg_left prob (sq_nonneg a),sq_nonneg (a*‖R x‖^2)]

theorem filter_charge (r : Orthogonal R) (x : E) (hx : ‖x‖=1) (prob : ‖R x‖^2≤u)
    (small : u≤1/2) (pa : 0≤a) (qa : a≤1)
    (U : Operator E) (live : ∀ v, U (R v)=U v) :
    ‖U (filtered R a x)‖^2/‖filtered R a x‖^2 ≤ (1-a)*‖U x‖^2 := by
  obtain ⟨n,d⟩ := norm_cap r x hx prob small pa qa
  rw [div_le_iff₀ (by linarith : 0<‖filtered R a x‖^2)]
  have y : U (filtered R a x)=(1-a) • U x := by
    rw [filtered,map_sub,map_smul,live,sub_smul,one_smul]
  rw [y,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs]
  have h := mul_le_mul_of_nonneg_left n
    (mul_nonneg (sub_nonneg.mpr qa) (sq_nonneg ‖U x‖))
  linarith

#print axioms filter_norm
#print axioms norm_cap
#print axioms filter_loss
#print axioms filter_charge
end Weights

namespace Weights
open Finset
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J]

theorem physical_upper (R U : J → Operator E) (x : J → E) (u d L b e : ℝ)
    (size : (Fintype.card J:ℝ)=L) (pl : 1≤L) (pu : 0<u) (us : u≤1/2)
    (pd : 0≤d) (sm : d≤u)
    (r : ∀ i, Orthogonal (R i)) (hx : ∀ i, ‖x i‖=1)
    (prob : ∀ i, ‖R i (x i)‖^2≤u) (live : ∀ i v, U i (R i v)=U i v)
    (trial : (∑ i, ‖U i (x i)‖^2)≤d)
    (background : let v := fun i => filtered (R i) (d/(2*L*u)) (x i)
                  b ≤ (∑ i, (1-⟪x i,v i⟫_ℝ^2/‖v i‖^2))/2)
    (paid : let v := fun i => filtered (R i) (d/(2*L*u)) (x i)
            e ≤ ∑ i, ‖U i (v i)‖^2/‖v i‖^2) :
    b+e≤d-d^2/(4*L*u) := by
  let a := d/(2*L*u)
  have l : 0<L := by linarith
  have pa : 0≤a := by unfold a; positivity
  have qa : a≤1 := by
    rw [show a=d/(2*L*u) by rfl,div_le_iff₀ (by positivity)]
    nlinarith
  have first := sum_le_sum (s:=univ) (fun i _ =>
    filter_loss (r i) (x i) (hx i) (prob i) us pa qa)
  rw [sum_const,card_univ,nsmul_eq_mul,size] at first
  have g : b≤L*(2*a^2*u)/2 := background.trans (div_le_div_of_nonneg_right first (by norm_num))
  have second := sum_le_sum (s:=univ) (fun i _ =>
    filter_charge (r i) (x i) (hx i) (prob i) us pa qa (U i) (live i))
  rw [← mul_sum] at second
  have f := paid.trans (second.trans (mul_le_mul_of_nonneg_left trial (sub_nonneg.mpr qa)))
  apply (add_le_add g f).trans
  unfold a
  apply le_of_eq
  field_simp
  ring

theorem large_budget (d e : ℝ) (upper : d≤8/10^9)
    (dom : 104*e≤100*d) (L : ℝ) (p : 10^8≤L) (nonzero : 0<d) :
    e<L*(184/10^9-d)*d/(L*(184/10^9-d)+1/2) := by
  have t : 0<L := by linarith
  apply compare_prices _ _ _ _ _ (by linarith) t (by norm_num)
  have h : 17≤L*(184/10^9-d) := by nlinarith
  nlinarith [mul_le_mul_of_nonneg_right h (show 0≤d-e by linarith)]

#print axioms physical_upper
#print axioms large_budget
end Weights

namespace Weights
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P R : Operator E}

theorem angle (r : Orthogonal R) (v : E) (c : ℝ)
    (loss : (1-c^2)*‖P v‖^2≤‖P v-R (P v)‖^2) (c0 : 0≤c) :
    ⟪P v,R v⟫_ℝ ≤ c * ‖P v‖ * ‖R v‖ := by
  have e : ‖R (P v)‖≤c*‖P v‖ := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow]
    linarith [split_square r (P v)]
  have k := real_inner_le_norm (R (P v)) (R v)
  rw [r.sym,r.proj] at k
  exact k.trans (mul_le_mul_of_nonneg_right e (norm_nonneg _))

theorem two_pass (p : Orthogonal P) (r : Orthogonal R) (v : E) (c : ℝ)
    (c0 : 0≤c) (a : ⟪P v,R v⟫_ℝ ≤ c * ‖P v‖ * ‖R v‖) :
    (1-c)*‖v‖^2 ≤ ‖v-P v‖^2+‖v-R v‖^2 := by
  have e : ‖P v+R v‖^2≤(1+c)*(‖P v‖^2+‖R v‖^2) := by
    rw [norm_add_sq_real]
    linarith [mul_nonneg c0 (sq_nonneg (‖P v‖-‖R v‖))]
  have h := sq_nonneg ‖(1+c) • v-(P v+R v)‖
  rw [norm_sub_sq_real,norm_smul,mul_pow,Real.norm_eq_abs,sq_abs,
    real_inner_smul_left,inner_add_right,real_inner_comm (P v) v,
    real_inner_comm (R v) v,split_inner p v,split_inner r v] at h
  have l : ‖P v‖^2+‖R v‖^2≤(1+c)*‖v‖^2 := by
    apply le_of_mul_le_mul_left _ (show 0<1+c by positivity)
    linarith
  linarith [split_square p v,split_square r v]

theorem penalty (p : Orthogonal P) (r : Orthogonal R) (v : E) (c s : ℝ)
    (c0 : 0≤c) (s0 : 0≤s)
    (a : ⟪P v,R v⟫_ℝ ≤ (s*c)*‖P v‖*‖R v‖) :
    s*(1-c)*‖v‖^2 ≤ ‖v-P v‖^2+‖v-R v‖^2-(1-s)*‖v‖^2 := by
  linarith [two_pass p r v (s*c) (mul_nonneg s0 c0) a]

theorem reader_gap (s c : ℝ) (s0 : 1-1/2^37≤s)
    (rate : c^2≤1-1/338688) : 184/10^9≤s*(1-c)/8 := by
  have small : c≤1-1/(2*338688) := by nlinarith [sq_nonneg (1-c)]
  nlinarith

#print axioms angle
#print axioms two_pass
#print axioms penalty
#print axioms reader_gap
end Weights

namespace Weights
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {P R : Operator E} {v w : E}

noncomputable def both (P R : Operator E) (x : E) :=
  (x-P x)+(x-R x)

theorem inverse_vector (r : Orthogonal R) (hv : R v=v)
    (hw : P w=w) (htt : w-P (R w)=P v) :
    both P R (v+w+R w)=v := by
  simp only [both,map_add,hw,hv,r.proj]
  rw [← htt]
  abel

theorem inverse_scalar (p : Orthogonal P) (r : Orthogonal R) (hv : R v=v)
    (hw : P w=w) : ⟪v,v+w+R w⟫_ℝ=‖v‖^2+2*⟪P v,w⟫_ℝ := by
  rw [inner_add_right,inner_add_right,real_inner_self_eq_norm_sq,
    ← r.sym v w,hv,p.sym v w,hw]
  ring

theorem both_form (p : Orthogonal P) (r : Orthogonal R) (x : E) :
    ⟪both P R x,x⟫_ℝ=‖x-P x‖^2+‖x-R x‖^2 := by
  rw [both,inner_add_left,inner_sub_left,inner_sub_left,
    split_inner p,split_inner r,real_inner_self_eq_norm_sq]
  linarith [split_square p x,split_square r x]

theorem both_sym (p : Orthogonal P) (r : Orthogonal R) (x y : E) :
    ⟪both P R x,y⟫_ℝ=⟪x,both P R y⟫_ℝ := by
  simp only [both,inner_add_left,inner_sub_left,inner_add_right,inner_sub_right,p.sym,r.sym]

theorem dual_form (p : Orthogonal P) (r : Orthogonal R)
    (hv : R v=v) (hw : P w=w) (htt : w-P (R w)=P v) (x : E) :
    2*⟪v,x⟫_ℝ - (‖x-P x‖^2+‖x-R x‖^2) ≤ ‖v‖^2+2*⟪P v,w⟫_ℝ := by
  let y := v+w+R w
  have f : both P R y=v := inverse_vector r hv hw htt
  have nn : 0≤⟪both P R (x-y), x-y⟫_ℝ := by rw [both_form p r]; positivity
  have s : both P R (x-y)=both P R x-both P R y := by simp only [both,map_sub]; abel
  rw [s,f,inner_sub_left,inner_sub_right,inner_sub_right,both_form p r,
    both_sym p r x y,f,real_inner_comm v x] at nn
  have h : ⟪v,y⟫_ℝ=‖v‖^2+2*⟪P v,w⟫_ℝ := inverse_scalar p r hv hw
  linarith

#print axioms inverse_vector
#print axioms inverse_scalar
#print axioms both_form
#print axioms both_sym
#print axioms dual_form
end Weights

namespace Weights
open Finset

/- Each row in the one-defect sector has two routes into the two-defect
sector. The sum into the sector of zero defects has L inputs. -/
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {J : Type*} [Fintype J]

theorem pair_cost (x y : E) : ‖x+y‖^2≤2*(‖x‖^2+‖y‖^2) := by
  have h := sq_nonneg ‖x-y‖
  rw [norm_add_sq_real]
  rw [norm_sub_sq_real] at h
  linarith

omit [InnerProductSpace ℝ E] in
theorem joint_cost (v : J → E) :
    ‖∑ i, v i‖^2 ≤ (Fintype.card J:ℝ)*∑ i, ‖v i‖^2 := by
  have h := sum_mul_sq_le_sq_mul_sq univ (fun _ : J => (1:ℝ)) (fun i => ‖v i‖)
  simp only [one_mul,one_pow,sum_const,card_univ,nsmul_eq_mul,mul_one] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sum_le _ _) 2).trans h

theorem double_cost (f : J → J → E) (x : J → E) (β : ℝ)
    (e : ∀ i j, ‖f i j‖^2≤β*‖x i‖^2) :
    (∑ i,∑ j, ‖f i j+f j i‖^2)/2 ≤ 2*(Fintype.card J:ℝ)*β*∑ i,‖x i‖^2 := by
  have h : ∀ i j, ‖f i j+f j i‖^2≤2*(β*‖x i‖^2+β*‖x j‖^2) :=
    fun i j => (pair_cost _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add (e i j) (e j i)) (by norm_num))
  have a := sum_le_sum (s:=univ) (fun i _ => sum_le_sum (s:=univ) (fun j _ => h i j))
  simp only [← mul_sum,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul] at a
  linarith

theorem three_cost (f : J → J → E) (v x : J → E) (β : ℝ)
    (e : ∀ i j, ‖f i j‖^2≤β*‖x i‖^2) (p : ∀ i, ‖v i‖^2≤β*‖x i‖^2) :
    ‖∑ i, v i‖^2 + (∑ i,∑ j, ‖f i j+f j i‖^2)/2 ≤
       3*(Fintype.card J:ℝ)*β*∑ i,‖x i‖^2 := by
  have l := sum_le_sum (s:=univ) (fun i _ => p i)
  rw [← mul_sum] at l
  linarith [double_cost f x β e,(joint_cost v).trans
    (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) (Fintype.card J)))]

theorem absorb (a x y b : ℝ) (a0 : 0<a) (x0 : 0≤x) (y0 : 0≤y) (xy : b^2≤x*y) :
    -x/a≤a*y+2*b := by
  rw [div_le_iff₀ a0]
  by_cases p : y=0
  · have k : b=0 := by subst y; nlinarith
    subst b
    subst y
    linarith
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne y0 (Ne.symm p))
  nlinarith [sq_nonneg (a*y+b)]
  
theorem absorb_error (a c x y b : ℝ) (a0 : 0<a) (x0 : 0≤c*x) (y0 : 0≤y)
    (xy : b^2≤c*x*y) : -(c/a)*x ≤ a*y+2*b := by
  have h := absorb a (c*x) y b a0 x0 y0 xy
  rw [neg_mul,div_mul_eq_mul_div,← neg_div]
  exact h

#print axioms pair_cost
#print axioms joint_cost
#print axioms double_cost
#print axioms three_cost
#print axioms absorb
#print axioms absorb_error
end Weights

namespace Weights

theorem retain_middle (g h u a k b y w t : ℝ) (hg : 0<g) (hh : 0<h)
    (ua : 0≤u) (ka : 0≤k) (ba : 0≤b) (wa : 0≤w)
    (gap : g*b≤y) (price : u+k/h≤a*g) (mixed : t^2≤k*b*w) :
    (1-a)*y≤y-u*b+h*w+2*t := by
  have p : 0≤a := nonneg_of_mul_nonneg_left
    ((add_nonneg ua (div_nonneg ka hh.le)).trans price) hg
  have v := absorb_error h k b w t hh (mul_nonneg ka ba) wa mixed
  have e : (u+k/h)*b≤a*y := (mul_le_mul_of_nonneg_right price ba).trans
    (by rw [mul_assoc]; exact mul_le_mul_of_nonneg_left gap p)
  linarith

theorem lower_levels (g h u a k b y w t m z p r e : ℝ) (hg : 0<g) (hh : 0<h)
    (ua : 0≤u) (ka : 0≤k) (ba : 0≤b) (wa : 0≤w)
    (gap : g*b≤y) (price : u+k/h≤a*g) (mixed : t^2≤k*b*w)
    (za : 0≤z) (aa : a<1)
    (first : r^2≤z*y) (schur : z≤m+(1-a)*p)
    (total : p+(y-u*b+h*w+2*t)+2*r≤e) :
    -m/(1-a)≤e := by
  have h1 := retain_middle g h u a k b y w t hg hh ua ka ba wa gap price mixed
  have ya := (mul_nonneg hg.le ba).trans gap
  have v := absorb (1-a) z y r (sub_pos.mpr aa) za ya first
  rw [div_le_iff₀ (sub_pos.mpr aa)] at v ⊢
  have h2 : p+((1-a)*y+2*r)≤e := by linarith
  linarith [mul_le_mul_of_nonneg_right h2 (sub_nonneg.mpr aa.le)]

theorem upper_levels (g m u b w z e : ℝ) (hg : 0<g)
    (ua : 0≤u) (mb : u≤g)
    (wa : 0≤w) (wb : w≤b) (wz : g*w≤z) (mz : m≤z)
    (trial : (1+w)*e ≤ -z+u*w) :
    (1-u/g)*m/(1+b)≤ -e := by
  have x : 0≤1-u/g := sub_nonneg.mpr ((div_le_one hg).mpr mb)
  have r := mul_le_mul_of_nonneg_left wz (div_nonneg ua hg.le)
  rw [← mul_assoc,div_mul_cancel₀ _ hg.ne'] at r
  have p : e≤0 := by
    apply le_of_mul_le_mul_left _ (show 0<1+w by positivity)
    linarith [mul_le_mul_of_nonneg_right mb wa]
  rw [div_le_iff₀ (show 0<1+b by linarith)]
  linarith [mul_le_mul_of_nonneg_left mz x,mul_le_mul_of_nonpos_right wb p]

theorem split_bad (z t p b h η y : ℝ) (hη : 0<η) (hy : y^2≤z*t)
    (zt : 0≤z) (tt : 0≤t) (p0 : z≤p) (b0 : t≤h*b) :
    z+t+2*y≤(1+η)*p+(1+η⁻¹)*(h*b) := by
  have g := absorb η t z (-y) hη tt zt (by rwa [neg_sq,mul_comm])
  rw [neg_div,div_eq_inv_mul] at g
  linarith [mul_le_mul_of_nonneg_left p0 (show 0≤1+η by positivity),
    mul_le_mul_of_nonneg_left b0 (show 0≤1+η⁻¹ by positivity)]

#print axioms retain_middle
#print axioms lower_levels
#print axioms upper_levels
#print axioms split_bad
end Weights

namespace Weights

theorem tilt_eliminate (b x w t s k : ℝ) (sp : 0<s) (b0 : 0≤b) (w0 : 0≤w)
    (off : x^2≤t^2*s^2*b*w)
    (hyp : (1+s)/2*b+2*s*w+2*x≤k) :
    ((1+s)/2-t^2*s/2)*b≤k := by
  have h := absorb_error (2*s) (t^2*s^2) b w x (by positivity) (by positivity) w0 off
  rw [show t^2*s^2/(2*s)=t^2*s/2 by field_simp] at h
  linarith

theorem tilt_floor (s t : ℝ) (sa : 1-1/2^37≤s) (sb : s≤1) (tb : t^2≤1/2^36) :
    (1:ℝ)-11/10^12 ≤ (1+s)/2-t^2*s/2 := by
  linarith [mul_le_mul_of_nonneg_left sb (sq_nonneg t)]

noncomputable def copies : ℝ := 387028092977152000
noncomputable def gap : ℝ := 184/10^9
noncomputable def deltaMax : ℝ := 5/10^9
noncomputable def leakage : ℝ := 1/(6000*40^2)
noncomputable def eps : ℝ := (deltaMax + 3*leakage/(gap-deltaMax))/(gap*copies)
noncomputable def eta : ℝ := 12/(40*gap*copies)

theorem small_values (d : ℝ) (d0 : d≤deltaMax) :
    0<eps ∧ eps<1/2 ∧ 0<eta ∧ d<gap ∧
    d/copies+(3*leakage/copies)/(gap-d)≤eps*gap := by
  have e : gap>deltaMax := by norm_num [gap,deltaMax]
  have p : 0<copies := by norm_num [copies]
  have h : 0≤3*leakage/copies := by unfold leakage; positivity
  have k := div_le_div_of_nonneg_left h (sub_pos.mpr e) (sub_le_sub_left d0 gap)
  repeat' apply And.intro
  · norm_num [eps,gap,deltaMax,leakage,copies]
  · norm_num [eps,gap,deltaMax,leakage,copies]
  · norm_num [eta,gap,copies]
  · exact d0.trans_lt e
  · exact (add_le_add (div_le_div_of_nonneg_right d0 p.le) k).trans
      (by norm_num [eps,deltaMax,gap,leakage,copies])

theorem absorb_higher :
    (1+eta⁻¹)/(40*gap*copies)/(1-eps)≤1/6 := by
  norm_num [eps,eta,deltaMax,gap,leakage,copies]

theorem final_span :
    (1+eta)/(1-eps)/(1-11/10^12) < 1+4/10^11 ∧
    (1-1/2/(gap*copies))/(1+leakage/(gap^2*copies))/(1+78/(40*copies)) >
      1-15/10^12 := by
  norm_num [eps,eta,deltaMax,gap,leakage,copies]

#print axioms tilt_eliminate
#print axioms tilt_floor
#print axioms small_values
#print axioms absorb_higher
#print axioms final_span
end Weights

namespace Weights
open Finset
abbrev Five := Fin 5
abbrev Six := Fin 6
def first : Six → ℕ := ![2,2,2,2,1,1]
def rate : Five → ℕ := ![54600,131040,241920,94080,8400]
def link (i : Five) (j : Six) := j.val=i.val ∨ j.val=i.val+1
instance (i : Five) (j : Six) : Decidable (link i j) := by unfold link; infer_instance
def dual : Six → ℕ := ![54600,0,131040,94080,0,8400]
def best : Five → ℕ := ![65,156,0,112,5]

noncomputable def unitFee (p : Five → ℝ) (j : Six) := ∑ i, if link i j then p i / (rate i:ℝ) else 0
noncomputable def fee (p : Five → ℝ) (j : Six) := unitFee p j/(8*(first j:ℝ))

theorem dual_check : (∑ j, first j*dual j)=567840 ∧
    (∀ i, 0<rate i) ∧ (∀ j, 0<first j) ∧
    (∀ i, (∑ j, if link i j then dual j else 0) ≤ rate i) := by decide +kernel

theorem primal_check : (∑ i, best i)=338 ∧ (∀ i, rate i∣567840*best i) ∧
    (∀ j, (∑ i, if link i j then 567840*best i/rate i else 0)≥338*first j) := by
  decide +kernel

theorem charge_bound (p : Five → ℝ) (h : ∀ i,0≤p i) (i : Five) :
    (∑ j, (dual j:ℝ)*(if link i j then p i / (rate i:ℝ) else 0))≤p i := by
  have z : ∀ j, (dual j:ℝ)*(if link i j then p i / (rate i:ℝ) else 0) =
      (if link i j then (dual j:ℝ) else 0)*(p i/(rate i:ℝ)) := by
    intro j
    split <;> ring
  have a : (∑ j, if link i j then (dual j:ℝ) else 0)≤rate i := by
    have k := Nat.cast_le (α:=ℝ) |>.mpr (dual_check.2.2.2 i)
    simpa only [Nat.cast_sum,Nat.cast_ite,Nat.cast_zero] using k
  have k : 0<(rate i:ℝ) := by exact_mod_cast dual_check.2.1 i
  rw [sum_congr rfl (fun j _ => z j),← sum_mul]
  exact (mul_le_mul_of_nonneg_right a (div_nonneg (h i) k.le)).trans
    (by rw [mul_div_cancel₀ _ k.ne'])

theorem six_ceiling (p : Five → ℝ) (h : ∀ i,0≤p i) :
    ∃ j, fee p j≤(∑ i,p i)/4542720 := by
  have e := sum_le_sum (s:=univ) (fun i _ => charge_bound p h i)
  rw [sum_comm] at e
  simp_rw [← mul_sum] at e
  by_contra! v
  let c := (∑ i,p i)/4542720
  have l : ∀ j, (first j:ℝ)*(dual j:ℝ)*(8*c) ≤ (dual j:ℝ)*unitFee p j := by
    intro j
    have z := v j
    rw [fee,lt_div_iff₀ (show 0<8*(first j:ℝ) from mul_pos (by norm_num)
      (by exact_mod_cast dual_check.2.2.1 j))] at z
    unfold c
    linarith [mul_le_mul_of_nonneg_left z.le (Nat.cast_nonneg (α:=ℝ) (dual j))]
  have s := sum_lt_sum (s:=univ) (fun j _ => l j) (by
    refine ⟨0,mem_univ _,?_⟩
    have z := v 0
    change (∑ i,p i)/4542720 < unitFee p 0 / (8*(2:ℝ)) at z
    change (2:ℝ)*54600*(8*c)<54600*unitFee p 0
    unfold c
    linarith)
  rw [← sum_mul,show (∑ j, (first j:ℝ)*dual j)=567840 by exact_mod_cast dual_check.1] at s
  have a := s.trans_le e
  unfold c at a
  linarith

#print axioms dual_check
#print axioms primal_check
#print axioms charge_bound
#print axioms six_ceiling
end Weights

namespace Weights
open Finset
noncomputable def optimal (i : Five) := (best i:ℝ)/338

theorem is_law : pricing optimal := by
  refine ⟨fun i => by unfold optimal; positivity,?_⟩
  have h : (∑ i,(best i:ℝ))=338 := by exact_mod_cast primal_check.1
  unfold optimal
  rw [← sum_div,h]
  norm_num

theorem attains (j : Six) : 1/4542720≤fee optimal j := by
  have y : ∀ i, optimal i/(rate i:ℝ)=(↑(567840*best i/rate i):ℝ)/(338*567840) := by
    intro i
    have a := dual_check.2.1 i
    rw [optimal,Nat.cast_div (primal_check.2.1 i) (by exact_mod_cast a.ne'),Nat.cast_mul]
    push_cast
    ring
  have f : 0<(first j:ℝ) := by exact_mod_cast dual_check.2.2.1 j
  have h := Nat.cast_le (α:=ℝ) |>.mpr (primal_check.2.2 j)
  simp only [Nat.cast_sum,Nat.cast_mul,Nat.cast_ite,Nat.cast_zero,Nat.cast_ofNat] at h
  rw [fee,le_div_iff₀ (by positivity),unitFee]
  have z : ∀ i, (if link i j then optimal i/(rate i:ℝ) else 0) =
      (if link i j then (↑(567840*best i/rate i):ℝ) else 0)/(338*567840) := by
    intro i
    split
    · exact y i
    · simp
  rw [sum_congr rfl (fun i _ => z i),← sum_div]
  linarith

theorem zero_expense : optimal 2=0 := by
  rw [optimal,show best 2=0 by decide]
  norm_num

theorem optimal_game (p : Five → ℝ) (hp : pricing p) :
    ∃ j, fee p j ≤ 1/4542720 ∧ 1/4542720≤fee optimal j := by
  obtain ⟨j,hj⟩ := six_ceiling p hp.1
  rw [hp.2] at hj
  exact ⟨j,hj,attains _⟩

#print axioms is_law
#print axioms attains
#print axioms zero_expense
#print axioms optimal_game
end Weights

namespace Weights
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

structure WindowCert (M : Nine → Nine → ℕ) (D z : Nine → ℕ) (l h b : ℕ) : Prop where
  pos : 0<b ∧ ∀ i,0<z i
  sym : ∀ i j, M i j=M j i
  rows : ∀ i, b*mz M z i + 78*l*sizes i*z i≤ b*D i*z i
  unit : 0<∑ i,sizes i*z i^2
  test : b*(∑ i,D i*z i^2)≤78*h*(∑ i,sizes i*z i^2)+b*testMass M z

noncomputable def windowEnergy (M : Nine → Nine → ℕ) (D : Nine → ℕ) (x : Nine → E) :=
  (∑ i, (D i:ℝ)*‖x i‖^2)-quadratic (table M) x

def WindowRange (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (M : Nine → Nine → ℕ) (D : Nine → ℕ) (l h b : ℕ) :=
  (∀ x : Nine → E, 78*(l:ℝ)*clockNorm x≤ (b:ℝ)*windowEnergy M D x) ∧
  (∃ x : Nine → ℝ, 0<clockNorm x ∧ (b:ℝ)*windowEnergy M D x≤78*(h:ℝ)*clockNorm x)

variable {M : Nine → Nine → ℕ} {D z : Nine → ℕ} {l h b : ℕ}

theorem window_lower (H : WindowCert M D z l h b) (x : Nine → E) :
    78*(l:ℝ)*clockNorm x≤ (b:ℝ)*windowEnergy M D x := by
  have F := schur (table M) (fun i j => by unfold table; rw [H.sym i j])
    (fun _ _ => by unfold table; positivity) (asReal z)
    (fun i => by unfold asReal; exact_mod_cast H.pos.2 i) x
  have bp : 0<(b:ℝ) := by exact_mod_cast H.pos.1
  unfold windowEnergy clockNorm
  rw [mul_sub,le_sub_iff_add_le]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left F bp.le) _)
  rw [mul_sum,mul_sum,mul_sum,← sum_add_distrib]
  refine sum_le_sum (fun i _ => ?_)
  rw [cast_image,asReal]
  have h : (b:ℝ)*mz M z i+78*l*(sizes i:ℝ)*z i≤(b:ℝ)*D i*z i := by exact_mod_cast H.rows i
  have p : 0<(z i:ℝ) := by exact_mod_cast H.pos.2 i
  apply le_of_mul_le_mul_right _ p
  have y := mul_le_mul_of_nonneg_right h (sq_nonneg ‖x i‖)
  field_simp
  linarith

theorem window_trial (H : WindowCert M D z l h b) :
    0<clockNorm (asReal z) ∧ (b:ℝ)*windowEnergy M D (asReal z)≤78*(h:ℝ)*clockNorm (asReal z) := by
  rw [clockNorm,windowEnergy,cast_mass, mul_sub,sub_le_iff_le_add]
  simp only [asReal,Real.norm_eq_abs,sq_abs]
  constructor
  · exact_mod_cast H.unit
  · exact_mod_cast H.test

theorem certify_window (H : WindowCert M D z l h b) : WindowRange E M D l h b :=
  ⟨window_lower H,asReal z,window_trial H⟩

#print axioms window_lower
#print axioms window_trial
#print axioms certify_window
end Weights

namespace Weights
def prism0 : Nine → Nine → ℕ :=
  ![![0,0,78,0,78,0,52,0,0],
    ![0,0,0,0,78,0,52,0,0],
    ![78,0,0,0,0,0,52,0,0],
    ![0,0,0,0,0,0,0,52,52],
    ![78,78,0,0,0,0,0,0,0],
    ![0,0,0,0,0,0,0,0,52],
    ![52,52,52,0,0,0,0,0,0],
    ![0,0,0,52,0,0,0,0,0],
    ![0,0,0,52,0,52,0,0,0]]
def diag0 : Nine → ℕ := ![208,182,182,182,208,208,156,156,156]
def point0 : Nine → ℕ := ![216872371791182243951221446452676920583,158432816738110310268081655418166599522,184745609509948733693060193028117009885,216954,166238852361367642553073682362382713016,144687,207948430072418547256200558506942563493,136251,189973]
theorem prism_data0 : WindowCert prism0 diag0 point0 2045202333924738 2045202333924739 (10^16) := by
  constructor <;> decide +kernel
theorem prism_value0 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WindowRange E prism0 diag0 2045202333924738 2045202333924739 (10^16) := certify_window prism_data0
#print axioms prism_data0
#print axioms prism_value0
def prism1 : Nine → Nine → ℕ :=
  ![![0,0,78,0,78,0,52,0,0],
    ![0,0,0,0,78,0,52,0,20],
    ![78,0,0,0,0,0,52,0,20],
    ![0,0,0,0,0,0,0,52,48],
    ![78,78,0,0,0,0,0,0,20],
    ![0,0,0,0,0,0,0,0,48],
    ![52,52,52,0,0,0,0,0,0],
    ![0,0,0,52,0,0,0,0,0],
    ![0,20,20,48,20,48,0,0,0]]
def diag1 : Nine → ℕ := ![208,182,182,182,208,208,156,156,156]
def point1 : Nine → ℕ := ![1197228568054940834609378365731017377985,938330340758546860947787756624890350425,1050875877262887217482092632405451137651,182388680667017386976317798921545264814,971993214139052733024179479750132075145,137415013931639345770210276828401348347,1158298582203545055593671097018094689105,66299976120558744345607940149923790278,521318192750053978736609616984754509287]
theorem prism_data1 : WindowCert prism1 diag1 point1 1660256776426291 1660256776426292 (10^16) := by
  constructor <;> decide +kernel
theorem prism_value1 {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] :
    WindowRange E prism1 diag1 1660256776426291 1660256776426292 (10^16) := certify_window prism_data1
#print axioms prism_data1
#print axioms prism_value1
end Weights

namespace Weights
open Finset
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

noncomputable def tension (v : ℕ → E) (k : ℕ) := ∑ i∈range k, ‖v (i+1)-v i‖^2

omit [InnerProductSpace ℝ E] in
theorem tension_pos (v : ℕ → E) (k : ℕ) : 0≤tension v k :=
  sum_nonneg (fun _ _ => sq_nonneg _)

omit [InnerProductSpace ℝ E] in
theorem stretch_path (v : ℕ → E) {i k : ℕ} (h : i≤k) :
    ‖v i-v 0‖^2≤(k:ℝ)*tension v k := by
  have t := sum_mul_sq_le_sq_mul_sq (range i) (fun _ => (1:ℝ)) (fun j => ‖v (j+1)-v j‖)
  simp only [one_pow,one_mul,sum_const,card_range,nsmul_eq_mul,mul_one] at t
  have p := norm_sum_le (range i) (fun j => v (j+1)-v j)
  rw [sum_range_sub] at p
  have e := (pow_le_pow_left₀ (norm_nonneg _) p 2).trans t
  exact e.trans (mul_le_mul (by exact_mod_cast h)
    (sum_le_sum_of_subset_of_nonneg (range_mono h) (fun _ _ _ => sq_nonneg _))
    (tension_pos v i) (by positivity))

theorem path_point (v : ℕ → E) {i k : ℕ} (h : i≤k) {c : ℝ}
    (pc : 0≤c) (qc : c≤1) (ends : c*‖v 0‖^2≤‖v k-v 0‖^2) :
    c*‖v i‖^2≤4*k*tension v k := by
  have first := ends.trans (stretch_path v (le_refl k))
  have r := pair_cost (v i-v 0) (v 0)
  rw [sub_add_cancel] at r
  have g := mul_le_mul_of_nonneg_left r pc
  have u := mul_le_mul_of_nonneg_right qc (sq_nonneg ‖v i-v 0‖)
  linarith [stretch_path v h]

theorem path_bound (v : ℕ → E) (m : ℕ → ℝ) (k : ℕ) (mn : ∀ i,0≤m i) {c : ℝ}
    (pc : 0≤c) (qc : c≤1) (ends : c*‖v 0‖^2≤‖v k-v 0‖^2) :
    c*(∑ i∈range (k+1),m i*‖v i‖^2)≤
      (∑ i∈range (k+1),m i)*(4*k*tension v k) := by
  rw [mul_sum,sum_mul]
  apply sum_le_sum
  intro i hi
  have e := Nat.le_of_lt_succ (mem_range.mp hi)
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (path_point v e pc qc ends) (mn i)

theorem cube_mass (k : ℕ) :
    6*(∑ i∈range k,((i:ℝ)+1)^2)=(k:ℝ)*(k+1)*(2*k+1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,Nat.cast_succ]
    linarith

theorem step_upper (k : ℕ) (d u : ℝ)
    (prob : 0≤u) (mass : (∑ i∈range k,((i:ℝ)+1)^2)≤d)
    (paid : 2*d*u≤1) : 2*(k:ℝ)^3*u ≤ 3 := by
  have h : 2*(k:ℝ)^3≤6*d := by
    nlinarith [cube_mass k,show 0≤(k:ℝ) by positivity]
  linarith [mul_le_mul_of_nonneg_right h prob]

#print axioms tension_pos
#print axioms stretch_path
#print axioms path_point
#print axioms path_bound
#print axioms cube_mass
#print axioms step_upper
end Weights

namespace Weights
open scoped InnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem first_bit (x y : E) (u p q : ℝ) (pu : 0≤u) (hp : u≤p) (hq : u≤q) :
    u/4*(‖x‖^2+‖y‖^2)≤p*‖x‖^2+q/2*‖x-y‖^2 := by
  have e := pair_cost (y-x) x
  rw [sub_add_cancel,norm_sub_rev y x] at e
  linarith [mul_le_mul_of_nonneg_left e pu,
    mul_le_mul_of_nonneg_right hp (sq_nonneg ‖x‖),
    mul_le_mul_of_nonneg_right hq (sq_nonneg ‖x-y‖),mul_nonneg pu (sq_nonneg ‖x‖)]

theorem anchor (Q : Operator E) (q : Orthogonal Q) (x y : E) (pass : Q y=y)
    (c : ℝ) (sound : ‖Q x‖^2≤(1-c)*‖x‖^2) : c*‖x‖^2≤‖y-x‖^2 := by
  have p := split_square q (x-y)
  rw [map_sub,pass,show x-y-(Q x-y)=x-Q x by abel] at p
  rw [norm_sub_rev y x]
  linarith [split_square q x,sq_nonneg ‖Q x-y‖]

theorem cubic_lower {b c k n e f : ℝ} (bp : 0<b) (kp : 0<k) (np : 0<n)
    (sound : c≤n*(4*k*e)) (charge : b*e≤8*k*f) :
    b*c/(32*n*k^2)≤f := by
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left sound bp.le,
    mul_le_mul_of_nonneg_left charge (show 0≤n*(4*k) by positivity)]

theorem first_order (L g ξ d : ℝ) (large : 1≤L) (g0 : 0<g) (ξ0 : 0<ξ)
    (d0 : 0≤d) (h : d≤g/2) :
    (g/(g+2*ξ))*d ≤ L*(g-d)*d/(L*(g-d)+ξ) := by
  have p : 0< L*(g-d) := mul_pos (by linarith) (by linarith)
  have w : g/2≤L*(g-d) := by nlinarith
  rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity)]
  linarith [mul_le_mul_of_nonneg_right w (mul_nonneg ξ0.le d0)]

#print axioms first_bit
#print axioms anchor
#print axioms cubic_lower
#print axioms first_order
end Weights

