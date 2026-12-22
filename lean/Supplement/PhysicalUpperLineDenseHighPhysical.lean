module

public import Supplement.PhysicalUpperLineDenseHighCentered
public import Supplement.FourCycleElementary

/-! On arbitrary centered real tests, the correctly normalized original joint
law and each actually chosen positive repaired law have the complete
star form as their leading term in the indicated prime range. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVRecords Sarkozy.Cuts
open Sarkozy.SpectralC Sarkozy.SpectralD.StarMatrix Sarkozy.Recentering Sarkozy.UpperComparison
set_option exponentiation.threshold 2048
variable {p : ℕ} [Fact p.Prime] {s : Bool}

noncomputable abbrev star (D : Insertion.Coeff) := softStarPart (p:=p) (fun i j => (D i j:ℝ))

private theorem reciprocal {z : ℝ} (h : close 92 z) : |1/z-1|≤1/2^90 := by
  have rt := normalized_close (r := 1) (by constructor <;> norm_num) h
  rw [abs_le]; constructor <;> linarith only [rt.1,rt.2]

theorem old_star (high : 2^216≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph s)).Nonempty)
    (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    |(oldPair hn₂).expect (fun z=>f z.1*g z.2)-form μ (star (original s)) f g| ≤ (1/4096)*rp p*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let D := original s
  let Z := Insertion.normalizer μ D
  have h4 := DLK.fourCycleBound DLK.Incidence.fourCycle (p:=p) (by omega)
  have k := kernel_bounds high h3 w h4 hn D (Insertion.old_edges s).1 (WeakExtraction.old_support s)
  have r := centered_price μ (Insertion.channelH D) (star D) f g (fun _=>0) (fun _=>0) (1/Z) (rp p) hf hg
    (fun _ => by norm_num) (fun _ => by norm_num) (reciprocal (old_normalizer high h3 w hn))
    (radius_small high) (fun u v => (k u v).1) (k f g).2
  dsimp only
  rw [oldPair_expect hn hn₂ h3 (fun x y=>f x*g y)]
  apply Eq.trans_le (congrArg (fun t=>|t-form μ (star D) f g|) ?_) r
  unfold form
  apply μ.expect_congr
  intro x
  apply μ.expect_congr
  intro y
  change (Insertion.channelH D x y/Z)*(f x*g y)=_
  ring

theorem component_star (v : Fin 3) (a : Fin 4) (hp : P3≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G (isRL v))).Nonempty) (hn₂ : (injLabellings (ZMod p) (fullGraph (isRL v))).Nonempty)
    (high : 2^216≤p) (data : ComponentEstimates v hp h3 w hn hn₂)
    (f g : (I → ZMod p) → ℝ) (hf : (halfLaw hn).expect f=0) (hg : (halfLaw hn).expect g=0) :
    let μ := halfLaw hn
    let Q := correctedComponent v hp h3 w hn hn₂ data a
    |Q.law.expect (fun z=>f z.1*g z.2)-form μ (star (component v a)) f g| ≤ (1/4096)*rp p*nrm μ f*nrm μ g := by
  let μ := halfLaw hn
  let D := component v a
  let Z := Insertion.normalizer μ D
  let Q := correctedComponent v hp h3 w hn hn₂ data a
  obtain ⟨u,t,hu,ht,rep⟩ := potentials v a hp h3 w hn hn₂ high data
  have h4 := DLK.fourCycleBound DLK.Incidence.fourCycle (p:=p) (by omega)
  have k := kernel_bounds high h3 w h4 hn D (Insertion.External.component_unit v a) (WeakExtraction.component_support v a)
  have r := centered_price μ (Insertion.channelH D) (star D) f g u t (1/Z) (rp p) hf hg hu ht
    (reciprocal (component_normalizer high h3 w v a hn)) (radius_small high) (fun f g => (k f g).1) (k f g).2
  dsimp only
  apply Eq.trans_le (congrArg (fun z=>|z-form μ (star D) f g|) ?_) r
  simp only [FiniteLaw.expect,form,Fintype.sum_prod_type,rep,mul_sum]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  change (μ.weight x*μ.weight y*(Insertion.channelH D x y/Z)*(1+u x+t y))*(f x*g y)=_
  ring

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.High
