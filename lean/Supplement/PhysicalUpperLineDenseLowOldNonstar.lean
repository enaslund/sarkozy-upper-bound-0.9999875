module

public import Supplement.SelectedUpperELSharpNonstar
public import Supplement.PhysicalUpperLineDenseHighForms
public import Sarkozy.F3Kernel.NonstarTransport

/-! The two physical old dense orientations reuse the exhaustively checked 3,024
EL22 cylinders. The common numbering is six times the matching label plus the chamber. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD Sarkozy.SpectralC
open Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts Sarkozy.InfluenceGlue
open WeakExtraction
open scoped InnerProductSpace
open Sarkozy.RecordInduction.UpperPrime
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 1000000
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000

private def code (i : EL.Site) : I := ⟨EL.siteRank i,by
  have a := i.val.1.isLt
  have b := i.val.2.1.val_lt
  unfold EL.siteRank
  omega⟩

private def chartEquiv : EL.Site ≃ I where
  toFun := code
  invFun := EL.Certificate.site
  left_inv := by decide +kernel
  right_inv := by decide +kernel

private def sgn (s : Bool) (i j : I) : ℤ := if edge s i j then 1 else if edge s j i then -1 else 0

private theorem geometry : ∀ s,
    (∀ i j : EL.Site, (i,j)∈EL.D.halfGraph.E ↔ (code i,code j)∈(halfGraph s).E) ∧
    (∀ i j : EL.Site, sgn s (code i) (code j)=EL.D.sgn i j) ∧
    (∀ i j : EL.Site, (i,j)∈EL.D.crossPairs ↔ (code i,code j)∈occupied (original s)) := by
  intro s
  cases s <;> decide +kernel

private theorem cross (s : Bool) :
    EL.D.crossPairs.map (chartEquiv.prodCongr chartEquiv).toEmbedding = occupied (original s) := by
  ext ⟨i,j⟩
  obtain ⟨i,rfl⟩ := chartEquiv.surjective i
  obtain ⟨j,rfl⟩ := chartEquiv.surjective j
  exact ((Finset.mem_map' (chartEquiv.prodCongr chartEquiv).toEmbedding).trans ((geometry s).2.2 i j))

variable {p : ℕ} [Fact p.Prime] {s : Bool}

private theorem kernel (hp : p≠2) (h3 : p%4=3) (x y : I → ZMod p) :
    nonstar (original s) x y = ∑ T∈nonstars (occupied (original s)), ∏ e∈T,chiPair (sgn s) e x y := by
  apply sum_congr rfl
  intro T _
  apply prod_congr rfl
  intro e _
  change (original s e.1 e.2:ℝ)*chiRe (y e.2-x e.1)=chiRe ((sgn s e.1 e.2:ZMod p)*(y e.2-x e.1))
  unfold original sgn
  by_cases a : edge s e.1 e.2
  · simp [a]
  by_cases b : edge s e.2 e.1
  · simp [a,b,chiRe_neg hp h3]
  · simp [a,b,chiRe]

/-- For both old physical 18-site orientations the complete nonstar contribution
to the bilinear form has price at most 372,000/p. The full EL law exists at every
selected prime by the same input used to form the original physical records. -/
theorem old_nonstar (hp : 2^46≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (h4 : FourCycleBound p)
    (hne : (injLabellings (ZMod p) EL.D.G).Nonempty)
    (hn : (injLabellings (ZMod p) (G s)).Nonempty) (f g : (I → ZMod p) → ℝ) :
    |High.form (halfLaw hn) (nonstar (original s)) f g| ≤
      (372000/(p:ℝ))*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let μ := EL.D.halfLaw hne
  have old (v : (EL.Site → ZMod p) → ℝ) :=
    EL.Certificate.nonstar_count hp w h4 hne (l2Map μ v)
  have source (u v : (EL.Site → ZMod p) → ℝ) :
      |(graphLaw EL.D.halfGraph (EL.D.half_nonempty hne)).expect (fun x => u x *
          (graphLaw EL.D.halfGraph (EL.D.half_nonempty hne)).expect (fun y =>
            (∑ T∈nonstars EL.D.crossPairs, ∏ e∈T,chiPair EL.D.sgn e x y)*v y))| ≤
        (372000/(p:ℝ))*Real.sqrt (μ.expect (fun x => u x^2))*Real.sqrt (μ.expect (fun y => v y^2)) := by
    simp_rw [←Cx.nsKer_eq]
    change |μ.expect (fun x => u x*μ.expect (fun y => Cx.nsKer EL.D x y*v y))|≤_
    rw [←kernelForm_apply,←Spectral.inner_l2Map_kernelOp,←norm_l2Map,←norm_l2Map]
    apply (abs_real_inner_le_norm _ _).trans
    exact (mul_le_mul_of_nonneg_left (old v) (norm_nonneg _)).trans_eq (by ring)
  have h := F3Kernel.nonstar_bound_equiv EL.D.halfGraph (halfGraph s) chartEquiv
    (geometry s).1 (EL.D.half_nonempty hne) (chart_nonempty hn) EL.D.crossPairs EL.D.sgn
    (sgn s) (geometry s).2.1 source f g
  rw [cross s] at h
  rw [High.form_nested]
  simp_rw [kernel (s:=s) (by omega : p≠2) h3]
  exact h.trans_eq (by rw [High.sqrt_energy,High.sqrt_energy])

end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
