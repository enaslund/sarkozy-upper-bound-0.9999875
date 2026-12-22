module
public import Supplement.PhysicalUpperLineDenseLowRLForms
public import Supplement.PhysicalUpperLineDenseLowPotentialBias
import all Supplement.PhysicalUpperLineDenseLowMixedForms

/-! The exact two marginal equations bound each centred potential--test
covariance on the independent physical chart. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.RL
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.F7Repair
open Sarkozy.Recentering Sarkozy.Cuts Rates
variable {p : ℕ} [Fact p.Prime]

private theorem first {X : Type*} [Fintype X] (ν : FiniteLaw (X×X)) (f : X→ℝ) :
    High.paired ν f (fun _=>1)=(margX ν).expect f := by simp only [High.paired,mul_one,expect_fst]
private theorem second {X : Type*} [Fintype X] (ν : FiniteLaw (X×X)) (f : X→ℝ) :
    High.paired ν (fun _=>1) f=(margY ν).expect f := by simp only [High.paired,one_mul,expect_snd]

variable (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
variable (hn : (injLabellings (ZMod p) (G (isRL 2))).Nonempty) (a : Fin 4)

theorem scaled (f g : (I→ZMod p)→ℝ) :
    let μ:=halfLaw hn
    let D:=component 2 a
    High.paired (rawPair 2 a hp h3 w hn) f g=
      (1/Insertion.normalizer μ D)*High.form μ (Insertion.channelH D) f g := by
  dsimp only
  simp only [High.paired,High.form,FiniteLaw.expect,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  let μ:=halfLaw hn
  let D:=component 2 a
  change (μ.weight x*μ.weight y*(Insertion.channelH D x y/Insertion.normalizer μ D))*(f x*g y)=_
  ring

variable (receipt : Receipt (halfLaw hn) a)
include receipt

theorem raw_bias (x) (rev : Bool) :
    let μ:=halfLaw hn
    let ν:=rawPair 2 a hp h3 w hn
    |(if rev then mY ν x else mX ν x)-μ.weight x|≤3970*rp p*μ.weight x := by
  let μ:=halfLaw hn
  let D:=component 2 a
  let ν:=rawPair 2 a hp h3 w hn
  have raw:=Insertion.raw_weights 2 a hp h3 w hn x
  change |(if rev then mY ν x else mX ν x)-μ.weight x|≤_
  have eq : (if rev then mY ν x else mX ν x)=μ.weight x*(Insertion.row μ D x rev/Insertion.normalizer μ D) := by
    cases rev
    · exact raw.1
    · exact raw.2
  rw [eq,show μ.weight x*(Insertion.row μ D x rev/Insertion.normalizer μ D)-μ.weight x=
    μ.weight x*(Insertion.row μ D x rev/Insertion.normalizer μ D-1) by ring,abs_mul,abs_of_nonneg (μ.nonneg _),mul_comm _ (μ.weight x)]
  by_cases ok : x∈injLabellings (ZMod p) (halfGraph (isRL 2))
  · exact mul_le_mul_of_nonneg_left ((abs_iff ..).mp (raw_row hp h3 w hn a receipt x ok rev)) (μ.nonneg _)
  · simp only [show μ.weight x=0 from ite_eq_right ok,zero_mul,le_refl]

theorem covariance (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL 2))).Nonempty)
    (data : ComponentEstimates 2 hp h3 w hn hn₂) (A B : (I→ZMod p)→ℝ)
    (fa : ∀ x,|A x|≤23500*rp p) (fb : ∀ x,|B x|≤16000*rp p)
    (rep : ∀ x y,(correctedComponent 2 hp h3 w hn hn₂ data a).law.weight (x,y)=
      (rawPair 2 a hp h3 w hn).weight (x,y)*(1+A x+B y))
    (f : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) :
    let μ:=halfLaw hn
    |μ.expect (fun x=>A x*f x)|≤398*rp p*nrm μ f ∧ |μ.expect (fun x=>B x*f x)|≤398*rp p*nrm μ f := by
  let μ:=halfLaw hn
  let ν:=rawPair 2 a hp h3 w hn
  let q:=correctedComponent 2 hp h3 w hn hn₂ data a
  let r:=rp p
  let H:=Insertion.channelH (p:=p) (component 2 a)
  let m:=oldMarginal hn₂
  let Z:=Insertion.normalizer μ (component 2 a)
  have rr:=radius hp
  have z: |1/Z|≤1.0001 := (inverses hp h3 w hn a receipt).2
  have szA:=Low.row_nrm μ A (mul_nonneg (by norm_num) rr.1) (fun x _=>fa x)
  have szB:=Low.row_nrm μ B (mul_nonneg (by norm_num) rr.1) (fun x _=>fb x)
  have mx : margX q.law=m := law_ext q.left
  have my : margY q.law=m := law_ext q.right
  have L:=paired_rep q.law ν A B rep f (fun _=>1)
  have R:=paired_rep q.law ν A B rep (fun _=>1) f
  simp only [mul_one,first,mx] at L
  simp only [mul_one,second,my] at R
  have target:=target_form hp h3 w hn hn₂ f hf
  have side (rev : Bool) : |if rev then (margY ν).expect f else (margX ν).expect f|≤189*r*nrm μ f := by
    have o:=one_form hp h3 w hn a receipt f hf rev
    have e:=mul_le_mul z o (abs_nonneg _) (by norm_num)
    have out : 1.0001*(188*r*nrm μ f)≤189*r*nrm μ f :=
      by nlinarith only [mul_nonneg rr.1 (nrm_nonneg μ f)]
    cases rev
    · simp only [Bool.false_eq_true,ite_false] at e ⊢
      rw [←first,scaled,abs_mul]
      exact e.trans out
    · simp only [ite_true] at e ⊢
      rw [←second,scaled,abs_mul]
      exact e.trans out
  have mixed (u v : (I→ZMod p)→ℝ) (zero : μ.expect u=0 ∨ μ.expect v=0) :
      |High.paired ν u v|≤201*r*nrm μ u*nrm μ v := by
    rw [show ν=rawPair 2 a hp h3 w hn from rfl,scaled,abs_mul]
    have h:=mul_le_mul z (mixed_form hp h3 w hn a receipt u v zero) (abs_nonneg _) (by norm_num)
    exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg rr.1 (nrm_nonneg μ u)) (nrm_nonneg μ v)])
  have cl: |High.paired ν f B|≤201*r*nrm μ f*(16000*r) := (mixed f B (Or.inl hf)).trans
    (mul_le_mul_of_nonneg_left szB (mul_nonneg (mul_nonneg (by norm_num) rr.1) (nrm_nonneg ..)))
  have cr: |High.paired ν A f|≤201*r*(23500*r)*nrm μ f := (mixed A f (Or.inr hf)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left szA (mul_nonneg (by norm_num) rr.1)) (nrm_nonneg ..))
  have tl:=expect_transfer μ (margX ν) A f (mul_nonneg (by norm_num) rr.1) (mul_nonneg (by norm_num) rr.1)
    (fun x=>raw_bias hp h3 w hn a receipt x false) fa
  have tr:=expect_transfer μ (margY ν) B f (mul_nonneg (by norm_num) rr.1) (mul_nonneg (by norm_num) rr.1)
    (fun x=>raw_bias hp h3 w hn a receipt x true) fb
  have pL:=potential_charge L tl target (side false) cl
  have R' : m.expect f=(margY ν).expect f+(margY ν).expect (fun x=>B x*f x)+High.paired ν A f := by linarith only [R]
  have pR:=potential_charge R' tr target (side true) cr
  have n0: 0≤r*nrm μ f := mul_nonneg rr.1 (nrm_nonneg ..)
  have nq:=mul_le_mul_of_nonneg_right rr.2 n0
  dsimp only
  exact ⟨pL.trans (by nlinarith only [nq,n0]),pR.trans (by nlinarith only [nq,n0])⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.RL
