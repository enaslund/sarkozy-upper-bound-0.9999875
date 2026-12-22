module

public import Supplement.PhysicalUpperMergeTransport

/-! Reconstruct the selected layer from a full bound and an inclusion of its
six queries after coordinate changes on the two halves. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Rename
open Finset Sarkozy.PartV Sarkozy.Labellings Sarkozy.UpperComparison Sarkozy.Recentering Sarkozy.Structured Sarkozy.PartVLaws

variable {ι : Type} [Fintype ι] [DecidableEq ι] (pr : ι → ℕ) [∀ i,Fact (pr i).Prime] (hne : UpperNonempty pr)
variable {t : PType × PType} {φ : pattern t} {r c ca cs : ℝ}

theorem raw_bound (D : LayerLaw pr hne t φ) (h : FullBounds pr hne t D.law r cs ca) (f g) :
    |change pr hne D.law f g| ≤ (cs+ca)*r*norm pr hne f*norm pr hne g := by
  rw [old_change pr hne t _ D.support,old_norm pr hne t,old_norm pr hne t]
  exact h.unsigned pr hne t f g

noncomputable def fromRenamed (D : FieldLaw pr hne t.1.field t.2.field)
    (e : Fin 2 → Equiv.Perm (Sites t.1.field t.2.field))
    (single : ∀ k,IsAutomorphism (fieldGraph t.1.field t.2.field (Fin 1)) (onLayers fun _ => e k))
    (query : ∀ y,D.law.weight y≠0 → ∀ j : Chamber,∀ i : ι,
      quadraticChar (ZMod (pr i)) (y (onLayers e (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (queryTarget j))) i-
        y (onLayers e (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (querySource j))) i)=1)
    (price : ∀ f g,|change pr hne (D.renamed pr hne e single).law f g| ≤ c*r*norm pr hne f*norm pr hne g) :
    Layer pr hne r t φ c c := by
  let E := D.renamed pr hne e single
  let L : LayerLaw pr hne t φ :=
    {law := E.law,support := E.support,translate := E.translate,supported_queries := by
      intro y hy
      obtain ⟨x,hx,rfl⟩ := (map_weight_ne_zero _ _ _).mp hy
      exact query x hx}
  have h (f g : test pr t.1.field t.2.field) :
      |recChangeForm pr hne t L.law f g| ≤ c*r*mnrm (recHalf pr hne t) (recU pr hne t) f*mnrm (recHalf pr hne t) (recU pr hne t) g := by
    rw [←old_change pr hne t _ L.support,←old_norm pr hne t,←old_norm pr hne t]
    change |change pr hne E.law f g|≤_
    exact price f g
  apply Layer.ofFullBounds pr L
  all_goals
    intro f g
    have h₁ := h f g
    have h₂ := h g f
    rw [mul_right_comm (c*r)] at h₂
  · exact (abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).1],by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).2]⟩)
  · exact (abs_le.mpr ⟨by linarith [(abs_le.mp h₁).1,(abs_le.mp h₂).2],by linarith [(abs_le.mp h₁).2,(abs_le.mp h₂).1]⟩)

noncomputable def fromFull (D : FieldLaw pr hne t.1.field t.2.field)
    (e : Fin 2 → Equiv.Perm (Sites t.1.field t.2.field))
    (single : ∀ k,IsAutomorphism (fieldGraph t.1.field t.2.field (Fin 1)) (onLayers fun _ => e k))
    (normAuto : ∀ k,IsAutomorphism (fieldGraph t.1.field t.2.field (Fin 2)) (onLayers fun _ => e k))
    (joint : IsAutomorphism (fieldGraph t.1.field t.2.field (Fin 2)) (onLayers e))
    (query : ∀ y,D.law.weight y≠0 → ∀ j : Chamber,∀ i : ι,
      quadraticChar (ZMod (pr i)) (y (onLayers e (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (queryTarget j))) i-
        y (onLayers e (upEmission (t.1.pat φ.1) (t.2.pat φ.2) (querySource j))) i)=1)
    (price : ∀ f g,|change pr hne D.law f g| ≤ c*r*norm pr hne f*norm pr hne g) :
    Layer pr hne r t φ c c := by
  apply fromRenamed pr hne D e single query
  intro f g
  rw [change_renamed pr hne D e single joint]
  have b := price (permute pr (e 0) f) (permute pr (e 1) g)
  rwa [norm_permute pr hne _ (normAuto 0),norm_permute pr hne _ (normAuto 1)] at b

end Sarkozy.RecordInduction.UpperRepair.Rename
