module

public import Supplement.PhysicalSelectedJointVariance
public import Sarkozy.UpperComparison.Acceptance

/-! The equality partition of a charged middle record identifies its matching
orientation and distinguishes it from both folds. -/
@[expose] public section
namespace Sarkozy.RecordInduction.Selected.Repair

open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.FirstStagePaper
  Sarkozy.BlockSpecPaper Sarkozy.OpsVariance Sarkozy.MiddleComparison Sarkozy.MainAnchor Sarkozy.SignedComponents

private theorem block_partition {ι W : Type} [Fintype ι] [DecidableEq ι] [Fintype W] [DecidableEq W]
    (pr : ι → ℕ) [∀ i,Fact (pr i).Prime] (i : ι) (G : OrientedGraph W)
    (hn : ∀ j, (injLabellings (ZMod (pr j)) G).Nonempty) (φ : Slot → W) {x : Slot → BlockLabel pr}
    (hx : (emit (blockGraphLaw pr G hn) φ).weight x≠0) (u v : Slot) : x u=x v ↔ φ u=φ v := by
  obtain ⟨y,hy,rfl⟩ := emit_support _ _ hx
  have h := Sarkozy.UpperComparison.blockGraphLaw_support pr G hn hy i
  rw [mem_injLabellings_iff_feasible] at h
  exact ⟨fun e => h.1 _ (mem_univ _) _ (mem_univ _) (congrFun e i),fun e => congrArg y e⟩

private theorem middle_partition {b : Blk} {G : OrientedGraph (Fin 3 × Fin 2)}
    (hn : ∀ j,(injLabellings (ZMod (primes b j)) G).Nonempty) (φ : ZMod 6 → Fin 3)
    {x} (hx : (emit (blockGraphLaw (primes b) G hn) (midEmission φ)).weight x≠0) (u v : ZMod 6) :
    x (u,0,0)=x (v,0,0) ↔ φ u=φ v := by
  obtain ⟨p,_⟩ := blockLeast_mem b
  have h := block_partition (primes b) p G hn (midEmission φ) hx (u,0,0) (v,0,0)
  simpa only [midEmission,Prod.mk.injEq,and_true] using h

private theorem prob_charges {X : Type*} [Fintype X] (μ : FiniteLaw X) : ∃ x, μ.weight x≠0 := by
  classical
  obtain ⟨x,_,hx⟩ := Finset.exists_ne_zero_of_sum_ne_zero (μ.total.trans_ne one_ne_zero)
  exact ⟨x,hx⟩

private theorem pattern_ne {b : Blk} {G H : OrientedGraph (Fin 3 × Fin 2)}
    (hn : ∀ j,(injLabellings (ZMod (primes b j)) G).Nonempty)
    (hm : ∀ j,(injLabellings (ZMod (primes b j)) H).Nonempty) (φ ψ : ZMod 6 → Fin 3)
    (hsep : ∃ u v,φ u=φ v ∧ ψ u≠ψ v) :
    (emit (blockGraphLaw (primes b) G hn) (midEmission φ)).weight≠
    (emit (blockGraphLaw (primes b) H hm) (midEmission ψ)).weight := by
  obtain ⟨u,v,he,hne⟩ := hsep
  obtain ⟨x,hx⟩ := prob_charges (emit (blockGraphLaw (primes b) G hn) (midEmission φ))
  intro hw
  exact hne ((middle_partition hm ψ (hw ▸ hx) u v).mp ((middle_partition hn φ hx u v).mpr he))

/-- The two selected matching orientations have different emitted laws on every actual block. -/
theorem oldMatchingRow_injective (w : Target.Weil) (b : Blk) : Function.Injective (oldMatchingRow w b) := by
  intro j k he
  by_contra hne
  have hsep : ∀ j k : Fin 2,j≠k → ∃ u v:ZMod 6,Labellings.matching j u=Labellings.matching j v ∧ Labellings.matching k u≠Labellings.matching k v := by decide +kernel
  exact pattern_ne (blockNonempty w b).E2 (blockNonempty w b).E2 (Labellings.matching j) (Labellings.matching k) (hsep j k hne) he

/-- The equality partition of each matching is distinct from each of the two selected folds. -/
theorem oldMatchingRow_ne_fold (w : Target.Weil) (b : Blk) (j k : Fin 2) : oldMatchingRow w b j≠oldFoldRow w b k := by
  have hsep : ∀ j k : Fin 2,∃ u v:ZMod 6,Labellings.matching j u=Labellings.matching j v ∧
      PType.pat .D (foldPat k) u≠PType.pat .D (foldPat k) v := by decide +kernel
  exact pattern_ne (blockNonempty w b).E2 (blockNonempty w b).F2 (Labellings.matching j) _ (hsep j k)

end Sarkozy.RecordInduction.Selected.Repair
