module

public import Supplement.SelectedUpperRowLayerCycleSupport

/-! Before cross-parity coincidences are deleted, the even and odd
reservoirs are independent. The maximal correlation of that product is
bounded by the larger of the two three-site correlations. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
open Finset Sarkozy.FiveType Sarkozy.JointRows Sarkozy.PartVLaws Sarkozy.Peyre
variable {p : ℕ} [Fact p.Prime]

open Classical in
noncomputable def fibre (b : Y p) (t : Fin 2) := univ.filter (fun z : T p×T p=>Part b t z.1 z.2)

noncomputable def partLaw (b : Y p) (t : Fin 2) (h : (fibre b t).Nonempty) :=
  Coll.unifOn (fibre b t) h

open Classical in
theorem part_weight (b : Y p) (t : Fin 2) (h : (fibre b t).Nonempty) (x y : T p) :
    (partLaw b t h).weight (x,y)=if Part b t x y then ((fibre b t).card:ℝ)⁻¹ else 0 := by
  change (if (x,y)∈fibre b t then _ else _) = _
  simp [fibre]

def pack (p : ℕ) : (Fin 2→T p×T p) ≃ Y p×Y p where
  toFun z := (fun i=>(z i).1,fun i=>(z i).2)
  invFun z i := (z.1 i,z.2 i)
  left_inv _ := rfl
  right_inv _ := rfl

noncomputable def base (b : Y p) (h : ∀ t,(fibre b t).Nonempty) :=
  (FiniteLaw.pi (fun t=>partLaw b t (h t))).map (pack p)

open Classical in
theorem base_weight (b : Y p) (h : ∀ t,(fibre b t).Nonempty) (x y : Y p) :
    (base b h).weight (x,y)=if ∀ t,Part b t (x t) (y t) then ∏t,((fibre b t).card:ℝ)⁻¹ else 0 := by
  rw [base,map_equiv_weight]
  change (∏ t,(partLaw b t (h t)).weight (x t,y t))=_
  simp_rw [part_weight]
  split
  next good => simp [good]
  next bad => obtain ⟨i,hi⟩ := not_forall.mp bad;exact prod_eq_zero (mem_univ i) (ite_eq_right hi)

theorem base_corr (b : Y p) (h : ∀ t,(fibre b t).Nonempty) {c : ℝ} (hc : 0≤c)
    (H : ∀ t,CorrLe (partLaw b t (h t)) Prod.fst Prod.snd c) : CorrLe (base b h) Prod.fst Prod.snd c := by
  let μ := fun t=>partLaw b t (h t)
  let L := (fun _:Fin 2=>@Prod.fst (T p) (T p))
  let R := (fun _:Fin 2=>@Prod.snd (T p) (T p))
  have hM := corrLe_of_maxCorr_le (Sarkozy.BlockRows.maxCorr_pi_le μ L R hc (fun i=>maxCorr_le_of_corrLe hc (H i)))
  intro f g hf hg
  change |((FiniteLaw.pi μ).map (pack p)).expect _|≤_
  simp only [base,FiniteLaw.expect_map] at hf hg ⊢
  exact hM f g hf hg

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerCycles
