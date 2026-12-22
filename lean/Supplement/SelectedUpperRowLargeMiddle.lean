module

public import Supplement.SelectedUpperRowLayerResidual

/-! In the long final upper interval, generic completion counting already
pays each fixed middle logarithmic price once the prime reaches 2^176. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LargeMiddle
open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs Sarkozy.TraceMixing
variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem step (hp : 2^176≤p) {n t : ℕ} (hn : n≤72) (ht : t≤20) :
    stepUpper (p:ℝ) t≤(1+1/2^60)*stepLower p n t := by
  let s := √(p:ℝ)
  have hi : (2:ℝ)^176≤p := by exact_mod_cast hp
  have hs : (2:ℝ)^88 ≤ s := (Real.le_sqrt (by norm_num) (Nat.cast_nonneg _)).mpr (by linarith)
  have e1 := mul_le_mul_of_nonneg_right (gradedA_le_twenty ht) (show 0 ≤ s from Real.sqrt_nonneg _)
  have e2 := gradedB_le_twenty ht
  have pow : (2:ℝ)^t≤2^20 := pow_le_pow_right₀ (by norm_num) ht
  have N := mul_le_mul pow (show (n:ℝ)≤72 by exact_mod_cast hn) (Nat.cast_nonneg _) (by norm_num : (0:ℝ)≤2^20)
  have sq : s*s=p := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have ex : softError p t ≤ 9000000*s := by change gradedA t*s+gradedB t≤_;linarith only [e1,e2,hs]
  have q : (2:ℝ)^88*s≤p := by simpa only [sq] using mul_le_mul_of_nonneg_right hs (show 0 ≤ s from Real.sqrt_nonneg _)
  have bound : (p:ℝ)+softError p t≤(1+1/2^60)*(p-softError p t-2^t*n) := by linarith only [ex,N,q,hs]
  have P : 0<(2:ℝ)^t := by positivity
  have H := div_le_div_of_nonneg_right bound P.le
  unfold stepUpper stepLower
  apply H.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)

private theorem count {V : Type} [Fintype V] [DecidableEq V] (hp : 2^176≤p) (W : WeilBound (ZMod p)) (G : OrientedGraph V)
   (N : Fintype.card V≤72) (deg : ∀ v,nbrCount G univ v≤20) (A : Finset V) :
    RowCounts.CountRatio G A p ((1+1/2^60)^72) := by
  intro x y hx hy
  have h := extCount_le_ratio W G deg (show 0≤(1+1/2^60:ℝ) by norm_num)
    (fun k hk=>by simpa only [ZMod.card] using step hp N hk) hx hy
  exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by norm_num)
    ((card_le_univ _).trans N)) (Nat.cast_nonneg _))

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
theorem gates : ∀ k : Fin 310, (1/2^50:ℚ) ≤ ((entry k).prices true .F).ell ∧
    (1/2^50:ℚ) ≤ ((entry k).prices true .L).ell ∧ (1/2^50:ℚ) ≤ ((entry k).prices false .L).ell := by decide +kernel

private theorem frame {V Y Q : Type} [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (hp : 2^176≤p) (W : WeilBound (ZMod p)) (G₁ G₂ : OrientedGraph V) (n₁ : (injLabellings (ZMod p) G₁).Nonempty)
    (n₂ : (injLabellings (ZMod p) G₂).Nonempty) (e : Fin 3 × Y≃V) (c : Q≃Y) (he : FrameEdges G₁ G₂ e)
    (N : Fintype.card V≤72) (d₁ : ∀v,nbrCount G₁ univ v≤20) (d₂ : ∀v,nbrCount G₂ univ v≤20)
    (E F : FiniteLaw (Fin 3→Q→ZMod p)) (eqE : E=(graphLaw G₂ n₂).map (rowRead e c))
    (eqF : F=(graphLaw G₁ n₁).map (rowRead e c)) (hs : GamSupported E F) {ell : ℝ} (hell : 1/2^50≤ell) (b : Q→ZMod p)
    (hb : (nuOf E).weight b≠0) : Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b≤Real.exp ell := by
  let q : ℝ := (1+1/2^60)^72
  have q0 : 0<q := by dsimp only [q];positivity
  have mid : (q*q)⁻¹ ≤ midDens E F b ∧ midDens E F b≤q*q := by
    rw [midDens_eq_ratio E F hs hb]
    apply RowCounts.mass_bounds _ _ (mul_pos q0 q0) _ b hb
    have eF : nuOf F = (graphLaw G₁ n₁).map (fun y=>rowRead e c y 1) := by rw [nuOf,eqF,map_map'];rfl
    have eE : nuOf E = (graphLaw G₂ n₂).map (fun y=>rowRead e c y 1) := by rw [nuOf,eqE,map_map'];rfl
    rw [eF,eE]
    exact RowCounts.cross G₁ G₂ n₁ n₂ (readsSet_mid e c) he.feas_mid q0.le q0.le (count hp W _ N d₁ _) (count hp W _ N d₂ _)
  have bound : q*q≤Real.exp ell := by
    dsimp only [q]
    rw [←pow_add];apply (one_add_pow_le (by norm_num : (0:ℝ)≤1/2^60) 144 (by norm_num)).trans
    apply le_trans _ (Real.add_one_le_exp _);linarith only [hell]
  rw [Real.exp_neg]
  exact ⟨(inv_anti₀ (mul_pos q0 q0) bound).trans mid.1,mid.2.trans bound⟩

theorem ordinary (k : Fin 310) (f : FieldTy) (hf : f≠.E) (hp : 2^176≤p) (W : WeilBound (ZMod p)) (h20 : (2:ℝ)^20≤p)
    (n : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl f
    let F := rowLaw2 (tailFieldLaws p n) .F rfl f
    let ell : ℝ := ((entry k).prices true (toFType f)).ell
    ∀b,(nuOf E).weight b≠0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b≤Real.exp ell := by
  intro E F ell
  apply frame hp W (fieldGraph .F (toFType f) (Fin 2)) (fieldGraph .E (toFType f) (Fin 2)) (n.two .F _) (n.two .E _)
    _ (cTwo f) (frameEdges_row0 f _) (card_vertices_le f (Fin 2) (by simp)).1 (fieldGraph_degree_two .F _) (fieldGraph_degree_two .E _)
    E F (two0E_eq p n f) (two0F_eq p n f) ((tail_upperDatumHyp p W h20 n).two0 f).supp
  have pE : (1/2^50:ℚ)≤((entry k).prices true (toFType f)).ell := by cases f with
    | E => exact (hf rfl).elim
    | F => exact (gates k).1
    | L => exact (gates k).2.1
  have h := (Rat.cast_le (K:=ℝ)).mpr pE
  push_cast at h;exact h

theorem reserved (k : Fin 310) (hp : 2^176≤p) (W : WeilBound (ZMod p)) (h20 : (2:ℝ)^20≤p) (n : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p n) .E rfl .L
    let F := rowLaw1 (tailFieldLaws p n) .F rfl .L
    let ell : ℝ := ((entry k).prices false .L).ell
    ∀b,(nuOf E).weight b≠0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b≤Real.exp ell := by
  intro E F ell
  apply frame hp W (fieldGraph .F .L (Fin 1)) (fieldGraph .E .L (Fin 1)) (n.one .F _) (n.one .E _)
    _ (cOne .L) (frameEdges_row0 .L _) (card_vertices_le .L (Fin 1) (by simp)).1 (fieldGraph_degree_one .F _) (fieldGraph_degree_one .E _)
    E F (one0E_eq p n .L) (one0F_eq p n .L) ((tail_upperDatumHyp p W h20 n).one0 .L).supp
  have h := (Rat.cast_le (K:=ℝ)).mpr (gates k).2.2
  push_cast at h;exact h

end Sarkozy.RecordInduction.UpperPrime.JointRows.LargeMiddle
