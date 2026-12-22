module

public import Supplement.SelectedUpperRowLayerJointRestriction

/-! Keep all complementary means, charging only the signed star coefficients
that are nonzero in the actual six-site matching and fold graphs. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.Labellings
  Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.UpperRecords
open LayerCycles (Y)
variable {p : ℕ} [Fact p.Prime]

def mcoeff (i j : I) : ℤ := if i.1=j.1 then LayerCycles.sign i.2 j.2 else 0
abbrev DE (i j : I) : ℝ := (mcoeff i j:ℝ)
def armR (d : I→I→ℤ) (i : I) (T : Finset I) : ℤ := (-1)^T.card*∏j∈T,d i j
def armC (d : I→I→ℤ) (j : I) (S : Finset I) : ℤ := ∏i∈S,d i j
def armCost (a : I→Finset I→ℤ) : ℕ := ∑i,∑T∈J,if a i T=0 then 0 else 2^T.card

theorem costs :
    armCost (armR mcoeff) + armCost (armC mcoeff) = 48 ∧
    armCost (armR coeff) + armCost (armC coeff) = 240 := by decide +kernel

theorem row_mean_sparse (hp : p≠2) (ν : I→FiniteLaw (ZMod p)) (A : I→Finset I→ℤ)
    (hA : ∀ i T, |(A i T:ℝ)|≤1) {κ β : ℝ} (hκ : 0≤κ) (hβ0 : 0≤β) (hβ1 : β≤1)
    (hd : ∀ i t,(ν i).weight t≤κ/p)
    (hm : ∀ i j t,(ν i).weight t≠0 → |mchi (ν j) t|≤β)
    (f g : (I→ZMod p)→ℝ) (hg : (blockLaw ν).expect g=0) :
    |bform ν ν (fun x y=>∑i,∑T∈J,(A i T:ℝ)*
      ((∏j∈T,(mchi (ν j) (x i)+phi (ν j) (x i) (y j)))-∏j∈T,phi (ν j) (x i) (y j))) f g| ≤
    (armCost A:ℝ)*(κ*(√(p:ℝ))⁻¹*β*nrm (blockLaw ν) f*nrm (blockLaw ν) g) := by
  let C := κ*(√(p:ℝ))⁻¹*β*nrm (blockLaw ν) f*nrm (blockLaw ν) g
  simp only [bform_sum]
  apply (abs_sum_le_sum_abs ..).trans
  have goal (i : I) :
      |∑T∈J,bform ν ν (fun x y=>(A i T:ℝ)*
        ((∏j∈T,(mchi (ν j) (x i)+phi (ν j) (x i) (y j)))-∏j∈T,phi (ν j) (x i) (y j))) f g| ≤
      ∑T∈J,((if A i T=0 then 0 else 2^T.card:ℕ):ℝ)*C := by
    apply (abs_sum_le_sum_abs ..).trans
    apply sum_le_sum
    intro T _
    by_cases z : A i T=0
    · simp [z,bform,FiniteLaw.expect]
    · rw [ite_eq_right z]
      push_cast
      have h := rowMean_term_bound hp ν ν i T (hA i T) hκ hβ0 hβ1 (hd i)
        (fun j _=>hd j) (fun j _=>hm i j) f g hg
      apply h.trans_eq
      dsimp only [C]
      ring
  apply (sum_le_sum fun i _=>goal i).trans_eq
  simp only [armCost,Nat.cast_sum,sum_mul,C]

theorem mean_cost (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : Y p)
    (hb : Function.Injective (unc b)) (d : I→I→ℤ) (hd : ∀i j, |(d i j:ℝ)|≤1)
    (f g : (I→ZMod p)→ℝ) (hf : (prodRef hp h3 W b hb).expect f=0)
    (hg : (prodRef hp h3 W b hb).expect g=0) :
    let ν := coord hp h3 W b hb
    |kf (blockLaw ν) (meanKernel ν (fun i j=>(d i j:ℝ)) J) f g| ≤
    ((armCost (armR d)+armCost (armC d):ℕ):ℝ)*(4001/1000*10*(√(p:ℝ))⁻¹^2)*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  intro ν
  let r := (√(p:ℝ))⁻¹
  let D' := fun i j=>(d i j:ℝ)
  have aeq (i T) : (armR d i T:ℝ)=coefA D' i T := by simp [armR,coefA,D']
  have beq (i T) : (armC d i T:ℝ)=coefB D' i T := by simp [armC,coefB,D']
  have hab (i T) : |(armR d i T:ℝ)|≤1 := by
    rw [aeq,coefA,abs_mul,abs_pow,abs_neg,abs_one,one_pow,one_mul];exact abs_prod_le_one T _ (hd i)
  have hbb (i T) : |(armC d i T:ℝ)|≤1 := by rw [beq];exact abs_coefB_le_one D' hd i T
  have rsmall := RowFoldE.inv_sqrt_le hp
  have dd (i : I) (t : ZMod p) : (ν i).weight t≤(4001/1000)/(p:ℝ) := LayerCycles.coord_density hp h3 W b hb i.1 i.2 t
  have mm (i j : I) := coord_mean hp h3 W b hb i.1 j.1 i.2 j.2
  have ra := row_mean_sparse (by omega : p≠2) ν (armR d) hab (by norm_num : (0:ℝ)≤4001/1000)
    (by positivity : 0≤10*r) (by dsimp only [r];linarith) dd mm f g hg
  have ca := row_mean_sparse (by omega : p≠2) ν (armC d) hbb (by norm_num : (0:ℝ)≤4001/1000)
    (by positivity : 0≤10*r) (by dsimp only [r];linarith) dd mm g f hf
  simp only [aeq] at ra
  simp only [beq] at ca
  rw [kf_eq_bform]
  unfold meanKernel
  rw [bform_add]
  nth_rw 2 [bform_swap]
  apply (abs_add_le ..).trans
  apply (add_le_add ra ca).trans_eq
  push_cast
  dsimp only [r]
  ring

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold.Joint
