module

public import Supplement.SelectedUpperRowIsolated

/-! The isolated middle row of FE and EE on the physical one- and two-layer
graphs. All 620 matching-field middle logarithmic prices cover this bound. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.IsolatedRow

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.BlockInputs
  Sarkozy.UpperRecords Sarkozy.TailCorr Sarkozy.FiveType Sarkozy.FiveType.TwoCoord

variable {Q V : Type} [Fintype Q] [DecidableEq Q] [Fintype V] [DecidableEq V]
  {p : ℕ} [Fact p.Prime]
local notation "X" => ZMod p

omit [DecidableEq Q] in
private theorem outer_ne (z : (Q → X) × (Q → X)) (b : Q → X) (t : X) (ht : t ∉ shifts z b)
    (i : Fin 2) (q j : Q) : ![z.1,z.2] i q+t ≠ b j := by
  intro he
  apply ht
  exact mem_image.mpr ⟨((i,q),j),mem_univ _,by change b j - ![z.1,z.2] i q = t; rw [← he]; abel⟩

omit [DecidableEq Q] in
private theorem new_injective (z : (Q → X) × (Q → X)) (b b' : Q → X) (t : X)
    (ht : t ∉ shifts z b') (hb : Function.Injective b') (hi : JInj ![z.1,b,z.2]) :
    JInj ![(translate t z).1,b',(translate t z).2] := by
  intro ⟨u,q⟩ ⟨v,j⟩ he
  fin_cases u <;> fin_cases v
  · exact hi (a₁ := (0,q)) (a₂ := (0,j)) (add_right_cancel (b := t) he)
  · exact (outer_ne z b' t ht 0 q j he).elim
  · exact hi (a₁ := (0,q)) (a₂ := (2,j)) (add_right_cancel (b := t) he)
  · exact (outer_ne z b' t ht 0 j q he.symm).elim
  · exact Prod.ext rfl (hb he)
  · exact (outer_ne z b' t ht 1 j q he.symm).elim
  · exact hi (a₁ := (2,q)) (a₂ := (0,j)) (add_right_cancel (b := t) he)
  · exact (outer_ne z b' t ht 1 q j he).elim
  · exact hi (a₁ := (2,q)) (a₂ := (2,j)) (add_right_cancel (b := t) he)

/-- The physical graph law admits every outer translate missing the new pins.
All old edges connect an outer label to an outer label. -/
private theorem graph_shift (G : OrientedGraph (Fin 3 × V)) (hn : (injLabellings X G).Nonempty)
    (e : Q ≃ V) (hed : ∀ a d, (a,d) ∈ G.E → a.1=0 ∧ d.1=2) (b b' : Q → X)
    (hb : Function.Injective b') (z : (Q → X) × (Q → X)) (t : X) (ht : t ∉ shifts z b') :
    let F := (graphLaw G hn).map (rowRead (Equiv.refl _) e)
    F.weight ![z.1,b,z.2] ≤ F.weight ![(translate t z).1,b',(translate t z).2] := by
  intro F
  let u := ![z.1,b,z.2]
  let v := ![(translate t z).1,b',(translate t z).2]
  let pack := (rowReadEquiv (p := p) e).symm
  change ((graphLaw G hn).map _).weight u ≤ ((graphLaw G hn).map _).weight v
  rw [graph_row_weight,graph_row_weight]
  by_cases old : pack u ∈ injLabellings X G
  · have hold := (mem_injLabellings_iff_feasible G (pack u)).mp old
    have hi : JInj u := by
      rintro ⟨a,q⟩ ⟨d,j⟩ he
      have h := hold.1 (a,e q) (mem_univ _) (d,e j) (mem_univ _)
      have hh : pack u (a,e q)=pack u (d,e j) := by simpa [pack,rowReadEquiv] using he
      exact Prod.ext ((Prod.mk.inj (h hh)).1) (e.injective (congrArg Prod.snd (h hh)))
    have hv := new_injective z b b' t ht hb hi
    have new : pack v ∈ injLabellings X G := by
      apply (mem_injLabellings_iff_feasible G _).mpr
      constructor
      · rintro ⟨a,q⟩ _ ⟨d,j⟩ _ he
        have h := hv (a₁ := (a,e.symm q)) (a₂ := (d,e.symm j)) he
        exact Prod.ext ((Prod.mk.inj h).1) (e.symm.injective (congrArg Prod.snd h))
      · rintro ⟨⟨a,q⟩,⟨d,j⟩⟩ he _ _
        obtain ⟨rfl,rfl⟩ := hed _ _ he
        have hh := hold.2 ((0,q),(2,j)) he (mem_univ _) (mem_univ _)
        change quadraticChar X ((z.2 (e.symm j)+t)-(z.1 (e.symm q)+t))=1
        rwa [add_sub_add_right_eq_sub]
    simp only [graphLaw,show (rowReadEquiv e).symm u ∈ injLabellings X G from old,
      show (rowReadEquiv e).symm v ∈ injLabellings X G from new,↓reduceIte,le_refl]
  · exact (show (graphLaw G hn).weight (pack u)=0 by simp [graphLaw,old]).le.trans ((graphLaw G hn).nonneg _)

private theorem outer_edges (Λ : Type) [Fintype Λ] :
    ∀ a d, (a,d) ∈ (fieldGraph .F .E Λ).E → a.1=0 ∧ d.1=2 := by
  rintro ⟨a,q,l⟩ ⟨d,j,m⟩ h
  have he := (mem_twoLayerEdges typeF typeE _).mp h
  change twoLayerEdge typeF typeE _ _ = true at he
  unfold twoLayerEdge typeF typeE at he
  simp only [Bool.or_false,Bool.and_eq_true,decide_eq_true_eq] at he
  exact Prod.mk.inj he.2

private theorem physical_middle {Λ : Type} [Fintype Λ] [DecidableEq Λ]
    (e : Q ≃ (FType.E.Obj × Λ)) (E F : FiniteLaw (Fin 3 → Q → X))
    (he : (injLabellings X (fieldGraph .E .E Λ)).Nonempty)
    (hf : (injLabellings X (fieldGraph .F .E Λ)).Nonempty)
    (lawE : E = (graphLaw (fieldGraph .E .E Λ) he).map (rowRead (Equiv.refl _) e))
    (lawF : F = (graphLaw (fieldGraph .F .E Λ) hf).map (rowRead (Equiv.refl _) e))
    (hs : GamSupported E F) (ell : ℝ)
    (hp : 4*Fintype.card Q^2 ≤ p) (hprice : 4*(Fintype.card Q:ℝ)^2 ≤ (p:ℝ)*ell)
    (b : Q → X) (hb : (nuOf E).weight b ≠ 0) :
    Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  apply middle_price E F (c := 1/((injLabellings X (fieldGraph .E .E Λ)).card:ℝ)) _ hs _ _ hp hprice b hb
  · intro w
    rw [lawE]
    exact edgeless_rows_weight _ (fieldGraph_EE_noEdge _) he (Equiv.refl _) e w
  · intro v
    rw [lawF]
    exact graph_middle_injective _ hf e v
  · intro b b' hb' z t ht
    rw [lawF]
    exact graph_shift _ hf e (outer_edges _) b b' hb' z t ht

end Sarkozy.RecordInduction.UpperPrime.IsolatedRow

namespace Sarkozy.RecordInduction.UpperPrime.JointRows

open Sarkozy.Labellings Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.BlockInputs Sarkozy.UpperRecords
  Sarkozy.TailCorr Sarkozy.FiveType Sarkozy.FiveType.TwoCoord

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem middle_prices : ∀ (k : Fin 310) (ordinary : Bool),
    let d : ℕ := if ordinary then 6 else 3
    4*d^2 ≤ (bandOf k).1 ∧ 0 ≤ ((entry k).prices ordinary .E).ell ∧
    (4*d^2:ℕ) ≤ ((bandOf k).1:ℚ)*((entry k).prices ordinary .E).ell := by decide +kernel

private theorem middle_at_prime (k : Fin 310) (ordinary : Bool) (p : ℕ) (hp : (bandOf k).1 ≤ p) :
    let d : ℕ := if ordinary then 6 else 3
    4*d^2 ≤ p ∧ 4*(d:ℝ)^2 ≤ (p:ℝ)*(((entry k).prices ordinary .E).ell:ℝ) := by
  obtain ⟨hx,hn,hh⟩ := middle_prices k ordinary
  refine ⟨hx.trans hp,?_⟩
  have h := (Rat.cast_le (K := ℝ)).mpr hh
  push_cast at h
  have ht := h.trans (mul_le_mul_of_nonneg_right (show ((bandOf k).1:ℝ) ≤ p by exact_mod_cast hp) (show (0:ℝ) ≤ ((entry k).prices ordinary .E).ell by exact_mod_cast hn))
  cases ordinary <;> exact ht


theorem two_middle (k : Fin 310) (p : ℕ) [Fact p.Prime] (hp : (bandOf k).1 ≤ p)
    (w : WeilBound (ZMod p)) (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p hn) .E rfl .E
    let F := rowLaw2 (tailFieldLaws p hn) .F rfl .E
    let ell : ℝ := ((entry k).prices true .E).ell
    ∀ b, (nuOf E).weight b ≠ 0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  intro E F ell b hb
  have h := middle_at_prime k true p hp
  have card : Fintype.card (FieldTy.E.Obj × ZMod 2) = 6 := by decide
  exact IsolatedRow.physical_middle (cTwo .E) E F (hn.two .E .E) (hn.two .F .E)
    (two0E_eq p hn .E) (two0F_eq p hn .E) ((tail_upperDatumHyp p w h20 hn).two0 .E).supp ell
    (by rw [card]; exact h.1) (by rw [card]; exact h.2) b hb

theorem one_middle (k : Fin 310) (p : ℕ) [Fact p.Prime] (hp : (bandOf k).1 ≤ p)
    (w : WeilBound (ZMod p)) (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p hn) .E rfl .E
    let F := rowLaw1 (tailFieldLaws p hn) .F rfl .E
    let ell : ℝ := ((entry k).prices false .E).ell
    ∀ b, (nuOf E).weight b ≠ 0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  intro E F ell b hb
  have h := middle_at_prime k false p hp
  have card : Fintype.card (FieldTy.E.Obj × Unit) = 3 := by decide
  exact IsolatedRow.physical_middle (cOne .E) E F (hn.one .E .E) (hn.one .F .E)
    (one0E_eq p hn .E) (one0F_eq p hn .E) ((tail_upperDatumHyp p w h20 hn).one0 .E).supp ell
    (by rw [card]; exact h.1) (by rw [card]; exact h.2) b hb

end Sarkozy.RecordInduction.UpperPrime.JointRows
