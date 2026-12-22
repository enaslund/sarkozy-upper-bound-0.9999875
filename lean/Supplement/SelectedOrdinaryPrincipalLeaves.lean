module

public import Supplement.SelectedOrdinaryPrincipalPivots
public import Supplement.SelectedOrdinaryPrincipalProjection

/-! The sharp H5 estimate survives the orthogonal projection onto a singleton
or pair of exterior coordinates. The predecessor is conditioned under the
genuine product law and is allowed to equal the variable pivot. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.ExtractionK Sarkozy.JointRows
  Sarkozy.JointRows.StarOps Sarkozy.JointRows.PaleyGauss Sarkozy.Labellings Sarkozy.Target
variable {p : ℕ} [Fact p.Prime]

theorem coordinate_good (hp : 10^14≤p) (W : WeilBound (ZMod p)) {b : Flat p} (hb : Function.Injective b)
    {x : Flat p} (h : (blockLaw (Base.sites hp W hb)).weight x≠0) (j : I) : x j∈A b j := by
  by_contra no
  apply h
  change (∏i,(Base.sites hp W hb i).weight (x i))=0
  exact prod_eq_zero (f:=fun i=>(Base.sites hp W hb i).weight (x i)) (mem_univ j) (show (Base.sites hp W hb j).weight (x j)=0 from ite_eq_right no)

theorem low (hp : 10^14≤p) (W : WeilBound (ZMod p)) (moving : MovingRoot)
    {b : Flat p} (hb : Function.Injective b) {T : Finset I} (ne : T.Nonempty) (small : T.card≤2) :
    let ν := Base.sites hp W hb
    let r := (√(p:ℝ))⁻¹
    nrm (blockLaw ν) (wOp ν T (ideal b T))^2≤
      (1+11*r)*r^2*((squareMass T:ℝ)+2833*r*(pinMass T:ℝ)^2) := by
  classical
  intro ν r
  let f := uncentered T (ideal b T)
  let c := bias p T (T.card-1)
  have proj:=pow_le_pow_left₀ (FiveType.nrm_nonneg ..) (norm_projected ν ne (ideal b T) c) 2
  apply proj.trans
  rw [←ip_self_eq]
  change (blockLaw ν).expect (fun x=>(f x+c)*(f x+c))≤_
  let i := ne.choose
  have hi : i∈T := ne.choose_spec
  rw [←Star.expect_condMean ν i]
  apply expect_le_of_charged
  intro x hx
  let D := T.erase i
  let E := D.image x
  have dc : D.card=T.card-1 := card_erase_of_mem hi
  have di : D.card≤1 := by omega
  have injD : Set.InjOn x (↑D) := by
    intro v hv u hu _
    exact (card_le_one.mp di v hv u hu)
  have ec : E.card=D.card := card_image_of_injOn injD
  have sep (k : I) : b k∉E := by
    intro m
    obtain ⟨j,_,eq⟩:=mem_image.mp m
    have z:=(mem_filter.mp (coordinate_good hp W hb hx j)).2.1
    exact z (mem_image.mpr ⟨k,mem_univ _,eq.symm⟩)
  have len : T.card=E.card+1 := by have n:=card_pos.mpr ne;omega
  have eq (z : ZMod p) : f (Function.update x i z)=pivotRaw b T E z := by
    unfold f uncentered pivotRaw
    apply FiniteLaw.expect_congr;intro t
    rw [←mul_prod_erase T _ hi,Function.update_self]
    have rem : (∏j∈D,chiR p (t-Function.update x i z j))=∏v∈E,chiR p (t-v) := by
      rw [prod_image injD]
      apply prod_congr rfl;intro j h
      rw [Function.update_of_ne (ne_of_mem_erase h)]
    change ideal b T t*(chiR p (t-z)*∏j∈D,chiR p (t-Function.update x i z j))=_
    rw [rem];ring
  have cc : c=bias p T E.card := congrArg (bias p T) (dc.symm.trans ec.symm)
  change (ν i).expect (fun z=>(f (Function.update x i z)+c)*(f (Function.update x i z)+c))≤_
  simp only [eq,cc,←sq]
  exact pivot_energy hp W moving hb i sep len small

end Sarkozy.RecordInduction.UpperPrime.JointRows.OrdinaryLayer.Principal
