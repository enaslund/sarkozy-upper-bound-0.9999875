module

public import Supplement.SelectedUpperRootHistoricalDegreeVariance
public import Sarkozy.TraceMixing.PairRow
public import Sarkozy.SpectralOne.Marginal

/-! Upon exposing a neighbour of the new vertex, its possible labels obey
nineteen fixed signs before the new constraint and twenty after it. Only
injectivity of the fixed labels is needed for the twenty-sign upper count. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
open Finset Sarkozy.Labellings Sarkozy.SpectralC Sarkozy.SpectralD Coincidence.Ordered
open DegreeBounds

variable {W : Type*} [Fintype W] [DecidableEq W] {p : ℕ} [Fact p.Prime]

private def incident (G : OrientedGraph W) (j : W) : OrientedGraph W where
  E := G.E.filter (fun e=>e.1=j ∨ e.2=j)
  loopless v h := G.loopless v (mem_filter.mp h).1
  oriented u v h h' := G.oriented u v (mem_filter.mp h).1 (mem_filter.mp h').1

omit [Fintype W] in
private theorem nbr_incident (G : OrientedGraph W) (A : Finset W) (j : W) :
    nbrCount (incident G j) A j=nbrCount G A j := by
  unfold nbrCount incident
  simp only [mem_filter,or_true,true_or,and_true]

private theorem adm_incident (G : OrientedGraph W) (A : Finset W) (j : W) (z : W→ZMod p) :
    vertexAdmissible (incident G j) A z j=vertexAdmissible G A z j := by
  unfold vertexAdmissible incident
  simp only [mem_filter,or_true,true_or,and_true]

omit [Fintype W] in
private theorem incident_feasible (G : OrientedGraph W) (A : Finset W) (j : W) (hj : j∉A)
    (z : W→ZMod p) (hinj : Set.InjOn z ↑A) : Feasible (ZMod p) (incident G j) A z := by
  refine ⟨fun _ hu _ hv hh=>hinj hu hv hh,?_⟩
  intro e he h1 h2
  rcases (mem_filter.mp he).2 with he|he
  · exact absurd (he ▸ h1) hj
  · exact absurd (he ▸ h2) hj

private theorem price_err (i : I) : Low.err (q i) 19 72≤1/20 ∧ Low.err (q i) 20 72≤11/100 := by
  cases i <;> decide +kernel

private theorem err {p : ℕ} (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (n : ℕ) (hn : n≤72) (t : ℕ) :
    TraceMixing.coarseErr p t n ≤ (Low.err (q i) t 72:ℝ) := by
  have hp0 : 0<(p:ℝ) := by have := (HistoricalGrid.floor52 (stage i)).trans hp; exact_mod_cast (by omega : 0<p)
  apply (TraceMixing.coarseErr_mono hp0 le_rfl hn).trans
  rw [←coarseError_eq_coarseErr (Nat.cast_nonneg p)]
  exact Low.err_bound (q i) (rate i hp) t 72

theorem base_card (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p)) (G : OrientedGraph W)
    (A : Finset W) (hn : A.card≤72) (j : W) (z : W→ZMod p) (hf : Feasible (ZMod p) G A z)
    (hd : nbrCount G A j=19) : (p:ℝ)≤560000*(vertexAdmissible G A z j).card := by
  have hp1 : 1≤(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have h := (Rat.cast_le (K:=ℝ)).mpr (price_err i).1
  push_cast at h
  have herr : TraceMixing.lowerErr (Fintype.card (ZMod p)) (nbrCount G A j) A.card ≤ 1/20 := by
    rw [ZMod.card,hd]
    exact (TraceMixing.lowerErr_le_coarseErr hp1 _ _).trans ((err i hp _ hn 19).trans h)
  have hh := TraceMixing.vertexAdmissible_ge G hw hf j herr
  rw [ZMod.card,hd] at hh
  linarith only [hh,hp1]

theorem new_card (i : I) (hp : HistoricalGrid.floor (stage i)≤p) (hw : WeilBound (ZMod p)) (G : OrientedGraph W)
    (A : Finset W) (hn : A.card≤72) (j : W) (hj : j∉A) (z : W→ZMod p) (hf : Set.InjOn z ↑A)
    (hd : nbrCount G A j=20) : ((vertexAdmissible G A z j).card:ℝ)≤(p:ℝ)/2^20*(111/100) := by
  have hp1 : 1≤(p:ℝ) := by exact_mod_cast (Fact.out : p.Prime).one_lt.le
  have hp0 : (0:ℝ)<p := by linarith
  have h := (Rat.cast_le (K:=ℝ)).mpr (price_err i).2
  push_cast at h
  let G' := incident G j
  have hdeg : nbrCount G' A j=20 := (nbr_incident G A j).trans hd
  have herr : softError (Fintype.card (ZMod p)) (nbrCount G' A j)/(Fintype.card (ZMod p):ℝ) ≤11/100 := by
    rw [ZMod.card,hdeg]
    exact (TraceMixing.softError_div_le_lowerErr hp0 20 A.card).trans ((TraceMixing.lowerErr_le_coarseErr hp1 _ _).trans ((err i hp _ hn 20).trans h))
  have hh := TraceMixing.vertexAdmissible_le G' hw (incident_feasible G A j hj z hf) j herr
  rw [ZMod.card,hdeg,adm_incident] at hh
  exact hh.trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.RootFrame.Exposure
