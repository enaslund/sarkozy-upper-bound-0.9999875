module
public import Supplement.PhysicalUpperLineDenseLRForms
public import Supplement.PhysicalUpperLineDenseLowRLCovariance
import all Supplement.PhysicalUpperLineDenseLowMixedForms

/-! Marginal-equation accounting for a specified physical mixture component. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
open Finset Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.F7Repair
open Sarkozy.Recentering Sarkozy.Cuts Rates
variable {p : ℕ} [Fact p.Prime]

private theorem first {X : Type*} [Fintype X] (ν : FiniteLaw (X×X)) (f : X→ℝ) :
    High.paired ν f (fun _=>1)=(margX ν).expect f := by simp only [High.paired,mul_one,expect_fst]
private theorem second {X : Type*} [Fintype X] (ν : FiniteLaw (X×X)) (f : X→ℝ) :
    High.paired ν (fun _=>1) f=(margY ν).expect f := by simp only [High.paired,one_mul,expect_snd]

theorem marginal_equations {X : Type*} [Fintype X] (μ m : FiniteLaw X) (ν q : FiniteLaw (X×X)) (A B f : X→ℝ)
    (mx : margX q=m) (my : margY q=m) (rep : ∀ x y,q.weight (x,y)=ν.weight (x,y)*(1+A x+B y))
    {U V J T N C D : ℝ} (u0 : 0≤U) (v0 : 0≤V) (j0 : 0≤J)
    (fa : ∀ x,|A x|≤U) (fb : ∀ x,|B x|≤V)
    (wx : ∀ x,|mX ν x-μ.weight x|≤J*μ.weight x) (wy : ∀ x,|mY ν x-μ.weight x|≤J*μ.weight x)
    (target : |m.expect f|≤T*nrm μ f) (left : |(margX ν).expect f|≤N*nrm μ f) (right : |(margY ν).expect f|≤N*nrm μ f)
    (cl : |High.paired ν f B|≤C*nrm μ f) (cr : |High.paired ν A f|≤D*nrm μ f) :
    |μ.expect (fun x=>A x*f x)|≤(T+N+C+J*U)*nrm μ f ∧
    |μ.expect (fun x=>B x*f x)|≤(T+N+D+J*V)*nrm μ f := by
  have L:=paired_rep q ν A B rep f (fun _=>1)
  have R:=paired_rep q ν A B rep (fun _=>1) f
  simp only [mul_one,first,mx] at L
  simp only [mul_one,second,my] at R
  have tl:=expect_transfer μ (margX ν) A f j0 u0 wx fa
  have tr:=expect_transfer μ (margY ν) B f j0 v0 wy fb
  have R' : m.expect f=(margY ν).expect f+(margY ν).expect (fun x=>B x*f x)+High.paired ν A f := by linarith only [R]
  exact ⟨(potential_charge L tl target left cl).trans_eq (by ring),(potential_charge R' tr target right cr).trans_eq (by ring)⟩

variable (v : Fin 3) (a : Fin 4) (sv : isRL v=false) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
variable (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty)
theorem scaled (f g : (I→ZMod p)→ℝ) :
    let μ:=halfLaw hn
    let D:=component v a
    High.paired (rawPair v a hp h3 w hn) f g=
      (1/Insertion.normalizer μ D)*High.form μ (Insertion.channelH D) f g := by
  dsimp only
  simp only [High.paired,High.form,FiniteLaw.expect,Fintype.sum_prod_type,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  let μ:=halfLaw hn
  let D:=component v a
  change (μ.weight x*μ.weight y*(Insertion.channelH D x y/Insertion.normalizer μ D))*(f x*g y)=_
  ring

include sv

theorem raw_bias (x) (rev : Bool) :
    let μ:=halfLaw hn
    let ν:=rawPair v a hp h3 w hn
    |(if rev then mY ν x else mX ν x)-μ.weight x|≤4070*rp p*μ.weight x := by
  let μ:=halfLaw hn
  let D:=component v a
  let ν:=rawPair v a hp h3 w hn
  have raw:=Insertion.raw_weights v a hp h3 w hn x
  change |(if rev then mY ν x else mX ν x)-μ.weight x|≤_
  have eq : (if rev then mY ν x else mX ν x)=μ.weight x*(Insertion.row μ D x rev/Insertion.normalizer μ D) := by
    cases rev
    · exact raw.1
    · exact raw.2
  rw [eq,show μ.weight x*(Insertion.row μ D x rev/Insertion.normalizer μ D)-μ.weight x=
    μ.weight x*(Insertion.row μ D x rev/Insertion.normalizer μ D-1) by ring,abs_mul,abs_of_nonneg (μ.nonneg _),mul_comm _ (μ.weight x)]
  by_cases ok : x∈injLabellings (ZMod p) (halfGraph (isRL v))
  · exact mul_le_mul_of_nonneg_left ((abs_iff ..).mp (raw_row v a sv hp h3 w hn x ok rev)) (μ.nonneg _)
  · simp only [show μ.weight x=0 from ite_eq_right ok,zero_mul,le_refl]

theorem covariance (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (data : ComponentEstimates v hp h3 w hn hn₂) (A B : (I→ZMod p)→ℝ)
    (fa : ∀ x,|A x|≤23820*rp p) (fb : ∀ x,|B x|≤16220*rp p)
    (rep : ∀ x y,(correctedComponent v hp h3 w hn hn₂ data a).law.weight (x,y)=
      (rawPair v a hp h3 w hn).weight (x,y)*(1+A x+B y))
    (f : (I→ZMod p)→ℝ) (hf : (halfLaw hn).expect f=0) :
    let μ:=halfLaw hn
    |μ.expect (fun x=>A x*f x)|≤438*rp p*nrm μ f ∧ |μ.expect (fun x=>B x*f x)|≤438*rp p*nrm μ f := by
  let μ:=halfLaw hn
  let ν:=rawPair v a hp h3 w hn
  let q:=correctedComponent v hp h3 w hn hn₂ data a
  let r:=rp p
  let H:=Insertion.channelH (p:=p) (component v a)
  let m:=oldMarginal hn₂
  let Z:=Insertion.normalizer μ (component v a)
  have rr:=radius hp
  have z: |1/Z|≤1.0001 := (inverses v a sv hp h3 w hn).2
  have szA:=Low.row_nrm μ A (mul_nonneg (by norm_num) rr.1) (fun x _=>fa x)
  have szB:=Low.row_nrm μ B (mul_nonneg (by norm_num) rr.1) (fun x _=>fb x)
  have side (rev : Bool) : |if rev then (margY ν).expect f else (margX ν).expect f|≤228*r*nrm μ f := by
    have o:=one_form v a sv hp h3 w hn f hf rev
    have e:=mul_le_mul z o (abs_nonneg _) (by norm_num)
    have out : 1.0001*(227*r*nrm μ f)≤228*r*nrm μ f := by nlinarith only [mul_nonneg rr.1 (nrm_nonneg μ f)]
    cases rev
    · simp only [Bool.false_eq_true,ite_false] at e ⊢
      rw [←first,scaled,abs_mul]
      exact e.trans out
    · simp only [ite_true] at e ⊢
      rw [←second,scaled,abs_mul]
      exact e.trans out
  have bnd (u t : (I→ZMod p)→ℝ) (zero : μ.expect u=0 ∨ μ.expect t=0) :
      |High.paired ν u t|≤241*r*nrm μ u*nrm μ t := by
    rw [show ν=rawPair v a hp h3 w hn from rfl,scaled,abs_mul]
    have h:=mul_le_mul z (mixed_form v a sv hp h3 w hn u t zero) (abs_nonneg _) (by norm_num)
    exact h.trans (by nlinarith only [mul_nonneg (mul_nonneg rr.1 (nrm_nonneg μ u)) (nrm_nonneg μ t)])
  have cl: |High.paired ν f B|≤(241*r*(16220*r))*nrm μ f :=
    (bnd f B (Or.inl hf)).trans ((mul_le_mul_of_nonneg_left szB (mul_nonneg (mul_nonneg (by norm_num) rr.1) (nrm_nonneg ..))).trans_eq (by ring))
  have cr: |High.paired ν A f|≤(241*r*(23820*r))*nrm μ f := (bnd A f (Or.inr hf)).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left szA (mul_nonneg (by norm_num) rr.1)) (nrm_nonneg ..))
  have q:=marginal_equations μ m ν q.law A B f (law_ext q.left) (law_ext q.right) rep
    (mul_nonneg (by norm_num) rr.1) (mul_nonneg (by norm_num) rr.1) (mul_nonneg (by norm_num) rr.1) fa fb
    (fun x=>raw_bias v a sv hp h3 w hn x false) (fun x=>raw_bias v a sv hp h3 w hn x true)
    (RL.target_form hp h3 w hn hn₂ f hf) (side false) (side true) cl cr
  have n0: 0≤r*nrm μ f := mul_nonneg rr.1 (nrm_nonneg ..)
  have nq:=mul_le_mul_of_nonneg_right rr.2 n0
  dsimp only
  exact ⟨q.1.trans (by nlinarith only [nq,n0]),q.2.trans (by nlinarith only [nq,n0])⟩

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low.LR
