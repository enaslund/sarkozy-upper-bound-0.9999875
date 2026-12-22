module

public import Supplement.PhysicalUpperStrictPrimeComparison
public import Supplement.PhysicalUpperRecordsMixture

/-! The repaired SS law emitted on the original eighteen field positions,
and its product over the actual primes of an upper block. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.TailCorr Sarkozy.F7Repair Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.PartVRecords

def emitHalves {F : Type} (z : Half F × Half F) (v : LayerVertex) : F :=
  if v.2.2=0 then z.1 (v.1,v.2.1) else z.2 (v.1,v.2.1)

def translateHalf {p : ℕ} (c : ZMod p) : Half (ZMod p) ≃ Half (ZMod p) :=
  Equiv.embeddingCongr (Equiv.refl Position) (Equiv.addRight c)

variable {p : ℕ} [Fact p.Prime] [Nonempty (Half (ZMod p))]

theorem repaired_shift (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (c : ZMod p) (x y : Half (ZMod p)) :
    (repaired φ hp h3).weight (translateHalf c x,translateHalf c y)=(repaired φ hp h3).weight (x,y) := by
  let T := translateHalf c
  let P := primeLaw φ (by omega : 166≤p) h3
  let D := oneWay φ hp h3
  have hp' (a b : Half (ZMod p)) : P.weight (T a,T b)=P.weight (a,b) := by
    have hg : Gate φ (T a) (T b) ↔ Gate φ a b := by
      unfold Gate
      change (∀ q∈querySet φ,quadraticChar (ZMod p) ((b q.2+c)-(a q.1+c))=1) ↔ _
      simp only [add_sub_add_right_eq_sub]
    change (indicator φ (T a) (T b):ℝ)/_= (indicator φ a b:ℝ)/_
    by_cases ha : Gate φ a b
    · simp [indicator,ha,hg.mpr ha]
    · have hbad : ¬Gate φ (T a) (T b) := fun h => ha (hg.mp h)
      simp [indicator,ha,hbad]
  have h := D.invariant T T hp' (fun _ => rfl) (fun _ => rfl)
  change (1+D.f (T x)+D.g (T y))*P.weight (T x,T y)=(1+D.f x+D.g y)*P.weight (x,y)
  rw [h.1,h.2,hp']

theorem repaired_gate (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) (z : Half (ZMod p) × Half (ZMod p))
    (hz : (repaired φ hp h3).weight z≠0) : Gate φ z.1 z.2 := by
  by_contra h
  apply hz
  change _*((indicator φ z.1 z.2:ℝ)/_)=0
  simp [indicator,h]

noncomputable def component (φ : Pattern) (hp : 2^47≤p) (h3 : p%4=3) :
    PrimeLayerLaw p (.S,.S) φ where
  law := (repaired φ hp h3).map emitHalves
  feasible y hy k := by
    obtain ⟨z,_,rfl⟩ := (PartVLaws.map_weight_ne_zero _ _ _).mp hy
    apply (mem_inj_noEdge _ (fieldGraph_EE_noEdge (Fin 1)) _).2
    fin_cases k
    · exact z.1.injective.comp graphPosition.injective
    · exact z.2.injective.comp graphPosition.injective
  queries y hy j := by
    obtain ⟨z,hz,rfl⟩ := (PartVLaws.map_weight_ne_zero _ _ _).mp hy
    have hj : (projected (.S,.S) φ (querySource j),projected (.S,.S) φ (queryTarget j))∈querySet φ :=
      mem_image_of_mem _ (mem_univ j)
    exact repaired_gate φ hp h3 z hz _ hj
  translate c y := by
    let T := translateHalf c
    let σ := T.prodCongr T
    let τ : (LayerVertex → ZMod p) ≃ (LayerVertex → ZMod p) := Equiv.piCongrRight fun _ => Equiv.addRight c
    exact map_weight_equivariant _ emitHalves σ τ (fun z => repaired_shift φ hp h3 c z.1 z.2) (fun z => by
      funext v
      change (if v.2.2=0 then z.1 (v.1,v.2.1)+c else z.2 (v.1,v.2.1)+c) =
        (if v.2.2=0 then z.1 (v.1,v.2.1) else z.2 (v.1,v.2.1))+c
      split <;> rfl) y

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
