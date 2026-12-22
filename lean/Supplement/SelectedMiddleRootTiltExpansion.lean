module

public import Supplement.SelectedMiddleRootTiltCollisionMasks

/-! The resummed identity for one individual square on the physical chart.
The constant part of the two-component product retains its sign, and its
positive collision deletion is carried by the complete product. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles

open Finset Sarkozy.PositiveRoots Sarkozy.RecordInduction.Selected
variable {p : ℕ} [Fact p.Prime]

noncomputable def phiEven (x y : Chart (ZMod p)) : ℝ := phi (charts x).1 (charts y).1
noncomputable def phiOdd (x y : Chart (ZMod p)) : ℝ := phi (charts x).2 (charts y).2
noncomputable def tiltFactor (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ := (1+u*score j x y)^2
noncomputable def oneComponent (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ :=
  ((phiEven x y-1)+(phiOdd x y-1))*tiltFactor u j x y
noncomputable def twoComponents (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ :=
  (phiEven x y-1)*(phiOdd x y-1)*(1+if hits (selectedPins j) x y then 0 else tiltFactor u j x y-1)
noncomputable def selectedDeletion (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ :=
  if hits (selectedPins j) x y then
    SpectralD.Cx.prodKer L21.cut x y+(phiEven x y+phiOdd x y-1)*(tiltFactor u j x y-1) else 0
noncomputable def otherDeletion (u : ℝ) (j : Fin 3) (x y : Chart (ZMod p)) : ℝ :=
  if hits (selectedPins j) x y then 0 else removed (otherPins j) x y*tiltFactor u j x y

omit [Fact p.Prime] in
private theorem not_disjoint {S : Finset L21.Edge} {x y : Chart (ZMod p)} (h : hits S x y) :
    ¬Disjoint (univ.image x) (univ.image y) := by
  obtain ⟨e,_,he⟩ := h
  exact not_disjoint_iff.mpr ⟨x e.1,mem_image.mpr ⟨e.1,mem_univ _,rfl⟩,mem_image.mpr ⟨e.2,mem_univ _,he.symm⟩⟩

/-- Exact physical integrand for one score. It holds pointwise on every good
output, even when the input has internal coincidences. -/
theorem resummed_identity (h3 : p%4=3) (x y : Chart (ZMod p)) (hx : good x) (j : Fin 3) (u : ℝ) :
    (2^L21.cut.crossPairs.card*L21.cut.cutK x y-1)*tiltFactor u j x y =
      oneComponent u j x y+twoComponents u j x y-selectedDeletion u j x y-otherDeletion u j x y := by
  have hprod : SpectralD.Cx.prodKer L21.cut x y=phiEven x y*phiOdd x y := product_components h3 x y
  have hphys := physical_components h3 x y
  change 2^L21.cut.crossPairs.card*L21.cut.cutK x y =
    (if Disjoint (univ.image x) (univ.image y) then phiEven x y*phiOdd x y else 0) at hphys
  rw [hphys]
  unfold oneComponent twoComponents selectedDeletion otherDeletion removed
  rw [hprod]
  by_cases hs : hits (selectedPins j) x y
  · simp only [hs,not_disjoint hs,↓reduceIte]; ring
  by_cases ho : hits (otherPins j) x y
  · simp only [hs,ho,not_disjoint ho,↓reduceIte]; ring
  by_cases hd : Disjoint (univ.image x) (univ.image y)
  · simp only [hs,ho,hd,↓reduceIte]; ring
  have hz : SpectralD.Cx.prodKer L21.cut x y=0 := by
    by_contra h
    exact (collision_covered h3 x y hx j h hd).elim hs ho
  rw [hprod] at hz
  simp only [hs,ho,hd,↓reduceIte]
  linarith only [congrArg (fun z : ℝ => z*tiltFactor u j x y) hz]

/-- The actual raw residual is the average of the three pointwise resummed
identities. -/
theorem physical_resummation (h3 : p%4=3) (x y : Chart (ZMod p)) (hx : good x) (u : ℚ) :
    remainder u x y = (1/3:ℝ)*∑ j,(oneComponent u j x y+twoComponents u j x y-
      selectedDeletion u j x y-otherDeletion u j x y) := by
  simp_rw [←resummed_identity h3 x y hx]
  rw [←mul_sum]
  unfold remainder base PartV.individualWeight tiltFactor
  simp only [score_eq]
  ring

end Sarkozy.RecordInduction.MiddleRoot.Tilt.Triangles
