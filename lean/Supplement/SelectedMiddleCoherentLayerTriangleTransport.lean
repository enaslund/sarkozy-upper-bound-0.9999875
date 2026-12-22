module

public import Supplement.SelectedMiddleCoherentLayerCubeDensity
public import Supplement.SelectedMiddleCoherentLayerTriangles
public import Sarkozy.Cuts.Projection
public import Sarkozy.PartVLaws.GraphRowRead
public import Sarkozy.Moments.Product

/-! Transfer a crossed two-triangle kernel estimate from independent uniform
cubes to the physical six-label graph half. Either triangle may be the active
one, independently in the two input halves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
open Sarkozy.Labellings Sarkozy.Cuts Sarkozy.Recentering Sarkozy.SpectralD

noncomputable def triangleIndex : (Bool × Fin 3) ≃ L21.Half :=
  Equiv.ofBijective _ tri_vertices

variable {p : ℕ} [Fact p.Prime]

noncomputable def triangleChart (b : Bool) : (L21.Half→ZMod p) ≃ Triple p × Triple p where
  toFun x := (restrictTriangle b x, restrictTriangle (!b) x)
  invFun v i := if (triangleIndex.symm i).1=b then v.1 (triangleIndex.symm i).2 else v.2 (triangleIndex.symm i).2
  left_inv x := by
    funext i
    obtain ⟨⟨k,j⟩,rfl⟩ := triangleIndex.surjective i
    change (if (triangleIndex.symm (triangleIndex (k,j))).1=b then _ else _) = _
    simp only [Equiv.symm_apply_apply]
    cases k <;> cases b <;> rfl
  right_inv v := by
    have ei (k : Bool) (i : Fin 3) : triangleIndex.symm (triVertex k i)=(k,i) := triangleIndex.symm_apply_apply (k,i)
    apply Prod.ext <;> funext i
    all_goals
      unfold restrictTriangle
      simp only [ei]
      cases b <;> rfl

noncomputable abbrev triLaw (p : ℕ) [Fact p.Prime] := FiniteLaw.uniform (Triple p)
noncomputable abbrev twinLaw (p : ℕ) [Fact p.Prime] := (triLaw p).product (triLaw p)

theorem triangle_transport (hp : 2^45≤p) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) L21.cut.G).Nonempty) (b b' : Bool)
    (K : Triple p × Triple p → Triple p × Triple p → ℝ) {C : ℝ} (hC : 0≤C)
    (bound : ∀ F G, |kernelForm (twinLaw p) (twinLaw p) K F G|≤C*nrm (twinLaw p) F*nrm (twinLaw p) G) (f g) :
    let μ := L21.cut.halfLaw hn
    |kernelForm μ μ (fun x y => K (triangleChart b x) (triangleChart b' y)) f g|
      ≤ (65*C)*nrm μ f*nrm μ g := by
  classical
  intro μ
  let ν := twinLaw p
  let d := fun k z => (μ.map (triangleChart k)).weight z / ν.weight z
  have pos (z) : 0<ν.weight z := by
    change 0<((FiniteLaw.uniform (Triple p)).product (FiniteLaw.uniform (Triple p))).weight z
    rw [FiniteLaw.uniform_product]
    exact inv_pos.mpr (by exact_mod_cast Fintype.card_pos)
  have deq (k z) : (μ.map (triangleChart k)).weight z=d k z*ν.weight z := (div_mul_cancel₀ _ (pos z).ne').symm
  have d0 (k z) : 0≤d k z := div_nonneg ((μ.map (triangleChart k)).nonneg _) (pos z).le
  have d65 (k z) : d k z≤65 := by
    apply (div_le_iff₀ (pos z)).mpr
    rw [PartVLaws.map_equiv_weight]
    have cap := physical_cube_density p (by omega) w hn ((triangleChart k).symm z)
    have card := Fintype.card_congr (triangleChart (p:=p) k)
    change _≤65*((FiniteLaw.uniform (Triple p)).product (FiniteLaw.uniform (Triple p))).weight z
    rw [FiniteLaw.uniform_product]
    simpa only [FiniteLaw.uniform,card] using cap
  have h := projection_density μ (triangleChart b) (triangleChart b') K ν ν hC
    (deq b) (deq b') (d0 b) (d0 b') (d65 b) (d65 b') bound f g
  norm_num at h
  linarith only [h]

end Sarkozy.RecordInduction.MiddleRoot.CoherentLayer
