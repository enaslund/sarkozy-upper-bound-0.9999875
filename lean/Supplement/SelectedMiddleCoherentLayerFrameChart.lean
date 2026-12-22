module

public import Supplement.SelectedMiddleCoherentLayerMatchCoordinates
public import Sarkozy.Cuts.CutTransport
public import Sarkozy.PositiveRoots.CoherentFrameOrder

/-! The physical layer half, in the six-coordinate order of the certified
coherent matrix, has precisely the graph law used in the degree-two frame
theorems. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD Sarkozy.PartV Sarkozy.Labellings
open Sarkozy.PositiveRoots.CoherentFrame

noncomputable def slot : Fin 6 ≃ L21.Half := Equiv.ofBijective L21.v MiddlePrimeInputs.halfAt21_bij
noncomputable def graph21 : OrientedGraph (Fin 6) where
  E := univ.filter fun e=> (L21.v e.1,L21.v e.2)∈L21.cut.halfGraph.E
  loopless := by decide +kernel
  oriented := by decide +kernel

theorem edge21 (i j : Fin 6) : (i,j)∈graph21.E ↔ (slot i,slot j)∈L21.cut.halfGraph.E := by
  change (_,_)∈univ.filter _ ↔ _
  simp only [mem_filter,mem_univ,true_and]
  rfl

theorem degree21 : ∀ j, nbrCount graph21 (univ.erase j) j≤2 := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

theorem graph_nonempty (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :
    (injLabellings (ZMod p) graph21).Nonempty := by
  obtain ⟨x,hx⟩ := L21.cut.half_nonempty hn
  refine ⟨fun i=>x (slot i),(inj_iso graph21 L21.cut.halfGraph slot edge21 _).mpr ?_⟩
  simpa only [Equiv.apply_symm_apply] using hx

noncomputable def sixLaw (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) :=
  graphLaw graph21 (graph_nonempty hn)

theorem law_expect (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (F : (L21.Half→ZMod p)→ℝ) :
    (L21.cut.halfLaw hn).expect F = (sixLaw hn).expect (fun x=>F (Matching.labels.symm x)) :=
  graphLaw_iso graph21 L21.cut.halfGraph slot edge21 (graph_nonempty hn) (L21.cut.half_nonempty hn) F

theorem law_form (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (K : (L21.Half→ZMod p)→(L21.Half→ZMod p)→ℝ)
    (f g : (L21.Half→ZMod p)→ℝ) :
    kernelForm (L21.cut.halfLaw hn) (L21.cut.halfLaw hn) K f g=
    kernelForm (sixLaw hn) (sixLaw hn) (fun x y=>K (Matching.labels.symm x) (Matching.labels.symm y))
      (f ∘ Matching.labels.symm) (g ∘ Matching.labels.symm) := by
  simp only [kernelForm_apply,law_expect,Function.comp_apply]

theorem law_energy (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (f : (L21.Half→ZMod p)→ℝ) :
    nrm (L21.cut.halfLaw hn) f^2 = ∑ x,graphWeight graph21 (graph_nonempty hn) x*‖((f (Matching.labels.symm x):ℝ):ℂ)‖^2 := by
  rw [nrm_sq_expect,law_expect]
  simp only [Complex.norm_real,Real.norm_eq_abs,sq_abs]
  rfl

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer.Frame
