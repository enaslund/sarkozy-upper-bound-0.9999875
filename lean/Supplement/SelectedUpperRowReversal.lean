module

public import Supplement.SelectedUpperRowMiddle

/-! The two marginal defects of the physical pinned row are conjugate under
reversing both graph coordinates and negating the labels. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RowReversal
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.BlockRows Sarkozy.FiveType
  Sarkozy.Labellings Sarkozy.FiveType.TwoCoord Sarkozy.UpperRecords

section Laws

variable {X : Type} [Fintype X] [DecidableEq X] (e : X ≃ X)

def Reverses (F : FiniteLaw (Fin 3 → X)) : Prop :=
  ∀ x b y, F.weight ![e y,e b,e x] = F.weight ![x,b,y]

private theorem middle (F : FiniteLaw (Fin 3 → X)) (hF : Reverses e F) (b : X) :
    (nuOf F).weight (e b) = (nuOf F).weight b := by
  rw [← sum_sum_weight_mid,← sum_sum_weight_mid]
  symm
  rw [sum_comm]
  exact Fintype.sum_equiv e _ _ fun y => Fintype.sum_equiv e _ _ fun x => (hF x b y).symm

/-- The right marginal inequality at b follows from the left one at the
reflected middle object, including normalization by the actual folded mass. -/
theorem right_of_left (E F : FiniteLaw (Fin 3 → X)) (hE : Reverses e E) (hF : Reverses e F)
    (sym : ∀ x b y, E.weight ![y,b,x] = E.weight ![x,b,y]) (hs : GamSupported E F) {c : ℝ}
    (h : ∀ b, (nuOf E).weight b ≠ 0 → nrm (nubOf E b)
      (fun x => kone (nubOf E b) (foldUnit E F b) x - 1) ≤ c)
    (b : X) (hb : (nuOf E).weight b ≠ 0) :
    nrm (nubOf E b) (fun x => kone' (nubOf E b) (foldUnit E F b) x - 1) ≤ c := by
  have hn := middle e E hE b
  have hbe := hn.trans_ne hb
  have w (x : X) : (nubOf E (e b)).weight (e x) = (nubOf E b).weight x := by
    rw [nubOf_weight E hbe,nubOf_weight E hb,hn,gamOf_weight_eq_sum,gamOf_weight_eq_sum]
    congr 1
    exact Fintype.sum_equiv e.symm _ _ fun y => by
      simpa only [e.apply_symm_apply] using (hE (e.symm y) b x).trans (sym x b (e.symm y))
  have hm : midDens E F (e b) = midDens E F b := by
    rw [midDens_eq_ratio _ _ hs hbe,midDens_eq_ratio _ _ hs hb,hn,middle e F hF b]
  have K (x y) : foldUnit E F (e b) (e y) (e x) = foldUnit E F b x y := by
    unfold foldUnit kernelOf
    rw [hm,hn,w,w,hF,mul_right_comm _ ((nubOf E b).weight y) _]
  have g (x : X) : kone (nubOf E (e b)) (foldUnit E F (e b)) (e x) = kone' (nubOf E b) (foldUnit E F b) x := by
    unfold kone kone'
    rw [← e.sum_comp (fun y => (nubOf E (e b)).weight y * foldUnit E F (e b) (e x) y)]
    simp only [w,K]
  have hh := h (e b) hbe
  have n := nrm_equiv e (μ := nubOf E b) (μ' := nubOf E (e b)) (fun x => (w x).symm)
    (fun x => kone' (nubOf E b) (foldUnit E F b) x - 1)
  rw [n]
  apply (le_of_eq ?_).trans hh
  apply congrArg (nrm _)
  funext x
  rw [←g (e.symm x),e.apply_symm_apply]
end Laws

section Graphs
variable {p : ℕ} [Fact p.Prime]
variable {V Q W : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q] [Fintype W] [DecidableEq W]

/-- Reversing every edge and negating every field label preserves a directed Paley labelling. -/
private theorem graph_reverse (G : OrientedGraph W) (hn : (injLabellings (ZMod p) G).Nonempty)
    (τ : W ≃ W) (hτ : Function.Involutive τ) (hed : ∀ u v, (u,v) ∈ G.E → (τ v,τ u) ∈ G.E)
    (z : W → ZMod p) : (graphLaw G hn).weight (fun v => -z (τ v)) = (graphLaw G hn).weight z := by
  let J (x : W → ZMod p) := fun v => -x (τ v)
  have hj (x : W → ZMod p) : J (J x) = x := by funext v; change - -x (τ (τ v)) = x v; rw [hτ v]; exact neg_neg _
  have go (x : W → ZMod p) (hx : x ∈ injLabellings (ZMod p) G) : J x ∈ injLabellings (ZMod p) G := by
    rw [mem_injLabellings_iff_feasible] at hx ⊢
    refine ⟨fun u _ v _ he => τ.injective (hx.1 _ (mem_univ _) _ (mem_univ _) (neg_inj.mp he)),?_⟩
    intro uv huv _ _
    have ht := hx.2 (τ uv.2,τ uv.1) (hed _ _ huv) (mem_univ _) (mem_univ _)
    change quadraticChar (ZMod p) (-x (τ uv.2) - -x (τ uv.1))=1
    rw [show -x (τ uv.2) - -x (τ uv.1) = x (τ uv.1)-x (τ uv.2) by abel]
    exact ht
  have he : J z ∈ injLabellings (ZMod p) G ↔ z ∈ injLabellings (ZMod p) G :=
    ⟨fun h => hj z ▸ go (J z) h,go z⟩
  change (if J z ∈ _ then _ else _) = (if z ∈ _ then _ else _)
  by_cases hz : z ∈ injLabellings (ZMod p) G
  · rw [ite_eq_left (he.mpr hz),ite_eq_left hz]
  · rw [ite_eq_right (fun h => hz (he.mp h)),ite_eq_right hz]

/-- The reverse-coordinate maps for the root, folded and matching graphs. -/
def objReverse : (f : FType) → Equiv.Perm f.Obj
  | .L => Equiv.neg _
  | .F => Equiv.swap 0 2
  | .E => Equiv.refl _

private theorem obj_involutive (f : FType) : Function.Involutive (objReverse f) := by
  unfold Function.Involutive; cases f <;> decide +kernel

def rowMap (e : Q ≃ V) (η : V ≃ V) (hi : Function.Involutive η) :
    (Q → ZMod p) ≃ (Q → ZMod p) where
  toFun x q := -x (e.symm (η (e q)))
  invFun x q := -x (e.symm (η (e q)))
  left_inv x := by funext q; simp only [e.apply_symm_apply,hi (e q),e.symm_apply_apply]; exact neg_neg _
  right_inv x := by funext q; simp only [e.apply_symm_apply,hi (e q),e.symm_apply_apply]; exact neg_neg _

variable {Λ : Type} [Fintype Λ] [DecidableEq Λ]

def second (f : FType) (Λ : Type) : Equiv.Perm (f.Obj × Λ) := (objReverse f).prodCongr (Equiv.refl _)

omit [Fintype Λ] [DecidableEq Λ] in
theorem second_involutive (f : FType) : Function.Involutive (second f Λ) :=
  fun ⟨i,_⟩ => Prod.ext (obj_involutive f i) rfl

private theorem reversed_edge (fold : Bool) (f : FType) (a b : Fin 3) (i j : f.Obj) :
    let t := if fold then typeF else typeE
    twoLayerEdge t f.rel (a,i,()) (b,j,()) =
      twoLayerEdge t f.rel (Equiv.swap 0 2 b,objReverse f j,()) (Equiv.swap 0 2 a,objReverse f i,()) := by
  revert a b i j; cases fold <;> cases f <;> decide +kernel

private theorem graph_row (G : OrientedGraph (Fin 3 × V)) (hn : (injLabellings (ZMod p) G).Nonempty)
    (η : V ≃ V) (hi : Function.Involutive η) (e : Q ≃ V)
    (hed : ∀ a d, (a,d) ∈ G.E → ((Equiv.swap 0 2 d.1,η d.2),(Equiv.swap 0 2 a.1,η a.2)) ∈ G.E) :
    Reverses (rowMap e η hi) ((graphLaw G hn).map (rowRead (Equiv.refl _) e)) := by
  intro x b y
  rw [graph_row_weight,graph_row_weight]
  let τ := (Equiv.swap (0:Fin 3) 2).prodCongr η
  have hτ : Function.Involutive τ := fun ⟨i,q⟩ => Prod.ext (Equiv.swap_apply_self _ _ _) (hi q)
  have eq : (rowReadEquiv e).symm ![rowMap e η hi y,rowMap e η hi b,rowMap e η hi x] =
      fun v => -((rowReadEquiv e).symm ![x,b,y]) (τ v) := by
    funext ⟨a,i⟩
    fin_cases a <;> simp [rowReadEquiv,rowMap,τ,Equiv.swap_apply_def]
  rw [eq]
  exact graph_reverse G hn τ hτ hed _

def physicalMap (f : FType) (e : Q ≃ f.Obj × Λ) : (Q → ZMod p) ≃ (Q → ZMod p) :=
  rowMap e (second f Λ) (second_involutive f)

private theorem fold_graph_row (f : FType) (e : Q ≃ f.Obj × Λ)
    (hn : (injLabellings (ZMod p) (fieldGraph .F f Λ)).Nonempty) :
    Reverses (physicalMap f e) ((graphLaw (fieldGraph .F f Λ) hn).map (rowRead (Equiv.refl _) e)) := by
  refine graph_row _ hn _ _ e ?_
  rintro ⟨a,i,l⟩ ⟨b,j,m⟩ h
  apply (mem_twoLayerEdges typeF f.rel _).mpr
  exact (reversed_edge true f a b i j).symm.trans ((mem_twoLayerEdges typeF f.rel _).mp h)

private theorem match_graph_row (f : FType) (e : Q ≃ f.Obj × Λ)
    (hn : (injLabellings (ZMod p) (fieldGraph .E f Λ)).Nonempty) :
    Reverses (physicalMap f e) ((graphLaw (fieldGraph .E f Λ) hn).map (rowRead (Equiv.refl _) e)) := by
  refine graph_row _ hn _ _ e ?_
  rintro ⟨a,i,l⟩ ⟨b,j,m⟩ h
  apply (mem_twoLayerEdges typeE f.rel _).mpr
  exact (reversed_edge false f a b i j).symm.trans ((mem_twoLayerEdges typeE f.rel _).mp h)

private theorem physical_right {f : FType} (e : Q ≃ f.Obj × Λ) (E F : FiniteLaw (Fin 3 → Q → ZMod p))
    (he : (injLabellings (ZMod p) (fieldGraph .E f Λ)).Nonempty)
    (hf : (injLabellings (ZMod p) (fieldGraph .F f Λ)).Nonempty)
    (lawE : E = (graphLaw (fieldGraph .E f Λ) he).map (rowRead (Equiv.refl _) e))
    (lawF : F = (graphLaw (fieldGraph .F f Λ) hf).map (rowRead (Equiv.refl _) e))
    (ex : ∀ (σ : Equiv.Perm (Fin 3)) (z : Fin 3 → Q → ZMod p), E.weight (z ∘ σ) = E.weight z)
    (hs : GamSupported E F) {c : ℝ}
    (left : ∀ b, (nuOf E).weight b ≠ 0 → nrm (nubOf E b) (fun x => kone (nubOf E b) (foldUnit E F b) x - 1) ≤ c)
    (b : Q → ZMod p) (hb : (nuOf E).weight b ≠ 0) :
    nrm (nubOf E b) (fun x => kone' (nubOf E b) (foldUnit E F b) x - 1) ≤ c :=
  right_of_left (physicalMap f e) E F (lawE ▸ match_graph_row _ e he) (lawF ▸ fold_graph_row _ e hf)
    (fun x b y => (piE_swap02 E ex x b y).symm) hs left b hb

end Graphs

set_option maxHeartbeats 1200000 in
theorem one_right (f : FieldTy) (p : ℕ) [Fact p.Prime] (w : WeilBound (ZMod p))
    (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) (c : ℝ) :
    let E := rowLaw1 (tailFieldLaws p hn) .E rfl f
    let F := rowLaw1 (tailFieldLaws p hn) .F rfl f
    (∀ b, (nuOf E).weight b ≠ 0 →
      nrm (nubOf E b) (fun x => kone (nubOf E b) (foldUnit E F b) x - 1) ≤ c) →
    ∀ b, (nuOf E).weight b ≠ 0 →
      nrm (nubOf E b) (fun x => kone' (nubOf E b) (foldUnit E F b) x - 1) ≤ c := by
  intro E F left b hb
  let h := (tail_upperDatumHyp p w h20 hn).one0 f
  exact physical_right (cOne f) E F (hn.one .E _) (hn.one .F _)
    (one0E_eq p hn f) (one0F_eq p hn f) h.exch h.supp left b hb

set_option maxHeartbeats 1200000 in
theorem two_right (f : FieldTy) (p : ℕ) [Fact p.Prime] (w : WeilBound (ZMod p))
    (h20 : (2:ℝ)^20 ≤ p) (hn : TailNonempty p) (c : ℝ) :
    let E := rowLaw2 (tailFieldLaws p hn) .E rfl f
    let F := rowLaw2 (tailFieldLaws p hn) .F rfl f
    (∀ b, (nuOf E).weight b ≠ 0 →
      nrm (nubOf E b) (fun x => kone (nubOf E b) (foldUnit E F b) x - 1) ≤ c) →
    ∀ b, (nuOf E).weight b ≠ 0 →
      nrm (nubOf E b) (fun x => kone' (nubOf E b) (foldUnit E F b) x - 1) ≤ c := by
  intro E F left b hb
  let h := (tail_upperDatumHyp p w h20 hn).two0 f
  exact physical_right (cTwo f) E F (hn.two .E _) (hn.two .F _)
    (two0E_eq p hn f) (two0F_eq p hn f) h.exch h.supp left b hb

end Sarkozy.RecordInduction.UpperPrime.RowReversal
