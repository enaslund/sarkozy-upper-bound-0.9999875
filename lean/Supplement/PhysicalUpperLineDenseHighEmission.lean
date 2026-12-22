module

public import Supplement.PhysicalUpperLineDenseHighSigned
public import Supplement.PhysicalUpperEmittedTensor
public import Supplement.PhysicalUpperLineDenseLayer

/-! Transport the proved changes to the matrices and the marginal on
the actual emitted half, for both signs and every changed pattern. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Finset Matrix Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
open Sarkozy.F7Repair UpperPrime.EL.Observed EmittedTensor
variable {p : ℕ} [Fact p.Prime] {s : Bool}

noncomputable def output (s : Bool) (φ : pattern (LineSwap.state s)) (x : I → ZMod p) : Output p :=
  upHalf ((LineSwap.state s).1.pat φ.1) ((LineSwap.state s).2.pat φ.2)
    (fun o=>x (unchart s o))

omit [Fact p.Prime] in
private theorem emit_read (φ : pattern (LineSwap.state s)) (z : (I → ZMod p)×(I → ZMod p)) :
    read φ (readPair s z)=(output s φ z.1,output s φ z.2) := by
  apply Prod.ext
  · rfl
  · rfl

omit [Fact p.Prime] in
private theorem recover (s : Bool) (x : FullSites s → ZMod p) : readPair s (chartHalf s 0 x,chartHalf s 1 x)=x := by
  have back (o) : site s (unchart s o)=o := (Equiv.ofBijective _ (chart s)).apply_symm_apply o
  funext u
  rcases u with ⟨a,b,k⟩
  fin_cases k <;> simp [readPair,chartHalf,vertex,back]

private theorem restore (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) : (oldPair hn₂).map (readPair s)=graphLaw _ hn₂ := by
  apply law_eq_of_expect
  intro f
  rw [FiniteLaw.expect_map,oldPair,FiniteLaw.expect_map]
  exact (graphLaw _ hn₂).expect_congr (fun z=>congrArg f (recover s z))

private theorem transpose_old (h3 : p%4=3) (hn : (injLabellings (ZMod p) (G s)).Nonempty)
    (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) (f g : (I → ZMod p) → ℝ) :
    paired (oldPair hn₂) f g=paired (oldPair hn₂) g f := by
  let D := original s
  let μ := halfLaw hn
  let K := Kdense μ (fun i j=>(D i j:ℝ))
  have flip : Insertion.oriented true D=D := by
    funext i j
    change -original s j i = original s i j
    rw [(Insertion.old_edges s).2.1 i j,neg_neg]
  have ks (x y) : K y x=K x y := by
    apply congrArg (·/Insertion.normalizer μ D)
    exact (Insertion.External.flip_kernel h3 D x y).symm.trans ((congrArg (fun d=>Insertion.External.kernel (p:=p) d x y) flip).trans (Insertion.External.single_kernel D x y))
  unfold paired
  rw [oldPair_expect hn hn₂ h3 (fun x y=>f x*g y),oldPair_expect hn hn₂ h3 (fun x y=>g x*f y)]
  change (μ.expect (fun x=>μ.expect (fun y=>K x y*(f x*g y))))=_
  rw [Cuts.expect_comm]
  apply μ.expect_congr
  intro y
  apply μ.expect_congr
  intro x
  change K x y*(f x*g y)=K y x*(g y*f x)
  rw [ks x y,mul_comm (f x)]
  
private theorem matrix_emit (Q : FiniteLaw ((I → ZMod p)×(I → ZMod p))) (φ : pattern (LineSwap.state s))
    (f g : Output p → ℝ) :
    f ⬝ᵥ (Nine.Strict.matrixOf ((Q.map (readPair s)).map (read φ)) *ᵥ g)=paired Q (f ∘ output s φ) (g ∘ output s φ) := by
  rw [Nine.Strict.matrix_form,pairForm_apply,FiniteLaw.expect_map,FiniteLaw.expect_map]
  exact Q.expect_congr (fun z=>by simp only [Function.comp_apply,emit_read])

private theorem marginal_emit (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty) (φ : pattern (LineSwap.state s)) :
    margX ((graphLaw _ hn₂).map (read φ))=(oldMarginal hn₂).map (output s φ) := by
  apply law_eq_of_expect
  intro f
  rw [←expect_fst,←restore hn₂,FiniteLaw.expect_map,FiniteLaw.expect_map,FiniteLaw.expect_map,←(oldPair_marginals hn₂).1,FiniteLaw.expect_map]
  exact (oldPair hn₂).expect_congr (fun z=>by simp only [Function.comp_apply,emit_read])

private theorem nrm_map {X Y : Type*} [Fintype X] [Fintype Y] [DecidableEq Y] (m : FiniteLaw X) (e : X → Y) (f : Y → ℝ) :
    nrm (m.map e) f=nrm m (f ∘ e) := by
  rw [←sqrt_energy,FiniteLaw.expect_map,←sqrt_energy]
  rfl

theorem emitted_change (v : Fin 3) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (high : 2^216≤p) (D : ComponentEstimates v hp h3 w hn hn₂)
    (φ : pattern (LineSwap.state (isRL v))) (changed : upperFate (ordinary _ φ)=.changed)
    (f g : Output p → ℝ) (sk : Bool) :
    let O := (graphLaw _ hn₂).map (read φ)
    let Q := (densePrimeLayer v hp h3 w hn hn₂ D φ changed).law.map (read φ)
    |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf Q) (Nine.Strict.matrixOf O) (1/2) (if sk then -(1/2) else 1/2)
      (if sk then 0 else 1) f g| ≤ rp p*((cap v false sk:ℝ)-(rebate v sk:ℝ)+1/1000)*nrm (margX O) f*nrm (margX O) g := by
  let s := isRL v
  let Q := correctedMixture v hp h3 w hn hn₂ D
  let O := oldPair hn₂
  let e := output (p:=p) s φ
  have obs (u : Output p → ℝ) : Observable observedSites (fun x=>((u ∘ e) x:ℂ)) :=
    emittedTest_observable s φ (fun y=>(u y:ℂ))
  have price := physical_signed v hp h3 w hn hn₂ high D (f ∘ e) (g ∘ e) (obs f) (obs g) sk
  have old := transpose_old h3 hn hn₂ (f ∘ e) (g ∘ e)
  dsimp only
  rw [marginal_emit,nrm_map,nrm_map]
  change |NormBoundsPaper2.chg1 (Nine.Strict.matrixOf ((Q.map (readPair s)).map (read φ))) _ _ _ _ f g|≤_
  rw [←restore hn₂]
  simp only [NormBoundsPaper2.chg1,matrix_emit]
  apply Eq.trans_le (congrArg (fun x : ℝ=>|x|) ?_) price
  dsimp only
  change _=signed sk (paired Q (f ∘ e) (g ∘ e)-paired O (f ∘ e) (g ∘ e))
    (paired Q (g ∘ e) (f ∘ e)-paired O (g ∘ e) (f ∘ e))
  rw [←old]
  cases sk <;> simp [signed] <;> ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
