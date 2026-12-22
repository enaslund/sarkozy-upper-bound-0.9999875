module

public import Supplement.PhysicalUpperStrictMarginalLaw
public import Supplement.SelectedUpperRowSampling

/-! Centered correlation between the two physical nine-label halves of the old
SS reference law in §26. Each half is a sample without replacement. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.Nine.Strict

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.TailCorr Sarkozy.Peyre
open Sarkozy.RecordInduction.UpperPrime.Sampling

abbrev LayerVertex := Fin 3 × Fin 3 × Fin 2

private def side (k : Fin 2) : Finset LayerVertex := univ.filter (fun v => v.2.2 = k)

private theorem read_side {F : Type} (k : Fin 2) (x y : LayerVertex → F) :
    (fun v : Position => x (v.1,v.2,k)) = (fun v : Position => y (v.1,v.2,k)) ↔
      (fun v : side k => x v) = (fun v : side k => y v) := by
  constructor
  · intro h
    funext ⟨⟨a,b,s⟩,hm⟩
    have hs : s=k := (mem_filter.mp hm).2
    subst s
    exact congrFun h (a,b)
  · intro h
    funext v
    exact congrFun h ⟨(v.1,v.2,k),mem_filter.mpr ⟨mem_univ _,rfl⟩⟩

/-- For the old edgeless graph, the 18 coordinates are jointly injective.
This gives the constant in the physical centered comparison before repair. -/
theorem old_correlation (p : ℕ) [Fact p.Prime] (hp : 21 ≤ p)
    (hn : (injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))).Nonempty) :
    let μ := graphLaw (fieldGraph .E .E (Fin 2)) hn
    maxCorr μ (fun x (v : Position) => x (v.1,v.2,0))
      (fun x (v : Position) => x (v.1,v.2,1)) ≤ 9/((p:ℝ)-20) := by
  intro μ
  have hw x : μ.weight x = if Good (∅ : Finset (ZMod p)) x then
        1/((injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))).card:ℝ) else 0 := by
    change (if _ then _ else _) = _
    simp [mem_inj_noEdge _ (fieldGraph_EE_noEdge _),Good]
  have h := disjoint_rows μ ∅ hw (by rw [card_empty]; decide) (by rwa [ZMod.card]) (side 0) (side 1)
    (by decide) (by decide)
  rw [maxCorr_congr μ (read_side 0) (read_side 1)]
  simpa only [show (side 0).card=9 by decide,Nat.cast_ofNat,ZMod.card] using h

/-- The price used for the old SS record in the paper dominates this
correlation throughout the finite upper range. -/
theorem old_paper_price (p : ℕ) [Fact p.Prime] (hp : 90 ≤ p)
    (hn : (injLabellings (ZMod p) (fieldGraph .E .E (Fin 2))).Nonempty) :
    let μ := graphLaw (fieldGraph .E .E (Fin 2)) hn
    maxCorr μ (fun x (v : Position) => x (v.1,v.2,0))
      (fun x (v : Position) => x (v.1,v.2,1)) ≤ 81/((p:ℝ)-89) := by
  have h : (90:ℝ) ≤ p := by exact_mod_cast hp
  exact (old_correlation p (by omega) hn).trans
    ((div_le_div_iff₀ (by linarith) (by linarith)).mpr (by linarith))

end Sarkozy.RecordInduction.UpperRepair.Nine.Strict
