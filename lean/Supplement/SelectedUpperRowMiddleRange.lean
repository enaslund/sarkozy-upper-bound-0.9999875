module

public import Supplement.SelectedUpperRowPrimeResidual

/-! Middle densities for the three outstanding upper-row geometries.
The actual graphs have maximum degrees 6, 10 and 5. Only 12, 24 and
12 vertices remain after fixing the middle row. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange

open Finset Sarkozy.PartV Sarkozy.PartVLaws Sarkozy.Labellings Sarkozy.BlockRows Sarkozy.UpperRecords
  Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.FiveType.TwoCoord Sarkozy.BlockInputs Sarkozy.TraceMixing

inductive Geometry | ordinaryFold | ordinaryLayer | reservedLayer deriving DecidableEq

def bits : Geometry → ℕ | .ordinaryFold => 120 | .ordinaryLayer => 112 | .reservedLayer => 118
def degree : Geometry → ℕ | .ordinaryFold => 6 | .ordinaryLayer => 10 | .reservedLayer => 5
private def sites : Geometry → ℕ | .ordinaryFold => 18 | .ordinaryLayer => 36 | .reservedLayer => 18
private def free : Geometry → ℕ | .ordinaryFold => 12 | .ordinaryLayer => 24 | .reservedLayer => 12
private def scale (g : Geometry) : ℕ := 2^(bits g/2)
private def alpha : Geometry → ℕ | .ordinaryFold => 98 | .ordinaryLayer => 3586 | .reservedLayer => 34
private def beta : Geometry → ℕ | .ordinaryFold => 31 | .ordinaryLayer => 511 | .reservedLayer => 15
private def delta (g : Geometry) : ℚ := (2*(alpha g:ℚ)+1)/(scale g)
private def logFloor : Geometry → ℚ
  | .ordinaryFold => 44/10^16 | .ordinaryLayer => 5/10^12 | .reservedLayer => 3/10^15

private theorem graded (g : Geometry) {t : ℕ} (h : t ≤ degree g) :
    gradedA t ≤ alpha g ∧ gradedB t ≤ beta g := by
  cases g <;> norm_num [degree] at h <;> interval_cases t <;> norm_num [gradedA,gradedB,alpha,beta]

private theorem step (g : Geometry) {p n t : ℕ} (hp : 2^(bits g) ≤ p)
    (hn : n ≤ sites g) (ht : t ≤ degree g) :
    stepUpper (p:ℝ) t ≤ (1+(delta g:ℝ))*stepLower p n t := by
  let s := Real.sqrt (p:ℝ)
  have hs : (scale g:ℝ) ≤ s := by
    apply (Real.le_sqrt (by positivity) (Nat.cast_nonneg _)).mpr
    exact_mod_cast (by cases g <;> rfl : scale g ^ 2 = 2^(bits g)).trans_le hp
  have hs0 : 0 ≤ s := Real.sqrt_nonneg _
  have sq : s*s=p := Real.mul_self_sqrt (Nat.cast_nonneg _)
  have big : (scale g:ℝ)*s ≤ p := (mul_le_mul_of_nonneg_right hs hs0).trans_eq sq
  have e := add_le_add (mul_le_mul_of_nonneg_right (graded g ht).1 hs0) (graded g ht).2
  change softError p t ≤ (alpha g:ℝ)*s+beta g at e
  have N : (2:ℝ)^t*n ≤ 2^degree g*sites g := mul_le_mul (pow_le_pow_right₀ (by norm_num) ht)
    (by exact_mod_cast hn) (Nat.cast_nonneg _) (by positivity)
  have b : (p:ℝ)+softError p t ≤ (1+(delta g:ℝ))*(p-softError p t-(2:ℝ)^t*n) := by
    cases g <;> norm_num [scale,bits,alpha,beta,degree,sites,delta] at hs big e N ⊢ <;>
      linarith only [hs,big,e,N]
  have hd : (0:ℝ) ≤ 1+(delta g:ℝ) := by cases g <;> norm_num [delta,scale,bits,alpha]
  have h := div_le_div_of_nonneg_right b (by positivity : (0:ℝ) ≤ 2^t)
  unfold stepUpper stepLower
  apply h.trans
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (le_max_right _ _) hd

private theorem frame (g : Geometry) {p : ℕ} [Fact p.Prime] {V Y Q : Type}
    [Fintype V] [DecidableEq V] [Fintype Q] [DecidableEq Q]
    (hp : 2^(bits g) ≤ p) (W : WeilBound (ZMod p)) (G₁ G₂ : OrientedGraph V)
    (n₁ : (injLabellings (ZMod p) G₁).Nonempty) (n₂ : (injLabellings (ZMod p) G₂).Nonempty)
    (e : Fin 3 × Y ≃ V) (c : Q ≃ Y) (he : FrameEdges G₁ G₂ e)
    (N : Fintype.card V ≤ sites g) (nf : (univ \ rowSet e 1).card ≤ free g)
    (d₁ : ∀ v, nbrCount G₁ univ v ≤ degree g) (d₂ : ∀ v, nbrCount G₂ univ v ≤ degree g)
    (E F : FiniteLaw (Fin 3 → Q → ZMod p)) (eqE : E=(graphLaw G₂ n₂).map (rowRead e c))
    (eqF : F=(graphLaw G₁ n₁).map (rowRead e c)) (supp : GamSupported E F)
    {ell : ℝ} (price : (logFloor g:ℝ) ≤ ell) (b : Q → ZMod p) (hb : (nuOf E).weight b ≠ 0) :
    Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  let d : ℝ := 1+(delta g:ℝ)
  have d1 : 1 ≤ d := by cases g <;> norm_num [d,delta,scale,bits,alpha]
  let q := d^(free g)
  have q0 : 0 < q := pow_pos (zero_lt_one.trans_le d1) _
  have counts (G : OrientedGraph V) (deg : ∀ v, nbrCount G univ v ≤ degree g) :
      RowCounts.CountRatio G (rowSet e 1) p q := by
    intro x y hx hy
    have h := extCount_le_ratio W G deg (zero_le_one.trans d1)
      (fun t ht => by simpa only [d,ZMod.card] using step g hp N ht) hx hy
    exact h.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ d1 nf) (Nat.cast_nonneg _))
  have mid : (q*q)⁻¹ ≤ midDens E F b ∧ midDens E F b ≤ q*q := by
    rw [midDens_eq_ratio E F supp hb]
    apply RowCounts.mass_bounds _ _ (mul_pos q0 q0) _ b hb
    have eF : nuOf F=(graphLaw G₁ n₁).map (fun y => rowRead e c y 1) := by rw [nuOf,eqF,map_map']; rfl
    have eE : nuOf E=(graphLaw G₂ n₂).map (fun y => rowRead e c y 1) := by rw [nuOf,eqE,map_map']; rfl
    rw [eF,eE]
    exact RowCounts.cross G₁ G₂ n₁ n₂ (readsSet_mid e c) he.feas_mid q0.le q0.le (counts _ d₁) (counts _ d₂)
  have arith : (1+delta g)^(free g)*(1+delta g)^(free g) ≤ 1+logFloor g := by
    cases g <;> decide +kernel
  have bound : q*q ≤ Real.exp ell := by
    have h : q*q ≤ 1+(logFloor g:ℝ) := by dsimp [q,d]; exact_mod_cast arith
    exact (h.trans (add_le_add_right price 1)).trans (by simpa [add_comm] using Real.add_one_le_exp ell)
  rw [Real.exp_neg]
  exact ⟨(inv_anti₀ (mul_pos q0 q0) bound).trans mid.1,mid.2.trans bound⟩

set_option maxHeartbeats 0 in
set_option maxRecDepth 40000 in
private theorem gates : ∀ k : Fin 310, logFloor .ordinaryFold ≤ ((entry k).prices true .F).ell ∧
    logFloor .ordinaryLayer ≤ ((entry k).prices true .L).ell ∧
    logFloor .reservedLayer ≤ ((entry k).prices false .L).ell := by decide +kernel

def ordinaryGeometry : FieldTy → Geometry | .L => .ordinaryLayer | _ => .ordinaryFold

variable {p : ℕ} [Fact p.Prime]

theorem ordinary (k : Fin 310) (f : FieldTy) (hf : f≠.E) (hp : 2^(bits (ordinaryGeometry f)) ≤ p)
    (W : WeilBound (ZMod p)) (h20 : (2:ℝ)^20≤p) (n : TailNonempty p) :
    let E := rowLaw2 (tailFieldLaws p n) .E rfl f
    let F := rowLaw2 (tailFieldLaws p n) .F rfl f
    let ell : ℝ := ((entry k).prices true (toFType f)).ell
    ∀ b, (nuOf E).weight b ≠ 0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  intro E F ell
  refine frame (ordinaryGeometry f) hp W (fieldGraph .F (toFType f) (Fin 2)) (fieldGraph .E (toFType f) (Fin 2))
    (n.two .F _) (n.two .E _) _ (cTwo f) (frameEdges_row0 f _) ?_ ?_ ?_ ?_
    E F (two0E_eq p n f) (two0F_eq p n f) ((tail_upperDatumHyp p W h20 n).two0 f).supp ?_
  · cases f <;> first | exact (hf rfl).elim | decide +kernel
  · cases f <;> first | exact (hf rfl).elim | decide +kernel
  · intro v
    rw [fieldGraph,nbrCount_twoLayer]
    cases f <;> first | exact (hf rfl).elim | revert v; decide +kernel
  · intro v
    rw [fieldGraph,nbrCount_twoLayer]
    cases f <;> first | exact (hf rfl).elim | revert v; decide +kernel
  · cases f with
    | E => exact (hf rfl).elim
    | F => exact (Rat.cast_le (K:=ℝ)).mpr (gates k).1
    | L => exact (Rat.cast_le (K:=ℝ)).mpr (gates k).2.1

theorem reserved (k : Fin 310) (hp : 2^(bits .reservedLayer) ≤ p)
    (W : WeilBound (ZMod p)) (h20 : (2:ℝ)^20≤p) (n : TailNonempty p) :
    let E := rowLaw1 (tailFieldLaws p n) .E rfl .L
    let F := rowLaw1 (tailFieldLaws p n) .F rfl .L
    let ell : ℝ := ((entry k).prices false .L).ell
    ∀ b, (nuOf E).weight b ≠ 0 → Real.exp (-ell) ≤ midDens E F b ∧ midDens E F b ≤ Real.exp ell := by
  intro E F ell
  refine frame .reservedLayer hp W (fieldGraph .F .L (Fin 1)) (fieldGraph .E .L (Fin 1))
    (n.one .F _) (n.one .E _) _ (cOne .L) (frameEdges_row0 .L _) ?_ ?_ ?_ ?_
    E F (one0E_eq p n .L) (one0F_eq p n .L) ((tail_upperDatumHyp p W h20 n).one0 .L).supp ?_
  · decide +kernel
  · decide +kernel
  · intro v; rw [fieldGraph,nbrCount_twoLayer]; revert v; decide +kernel
  · intro v; rw [fieldGraph,nbrCount_twoLayer]; revert v; decide +kernel
  · exact (Rat.cast_le (K:=ℝ)).mpr (gates k).2.2

end Sarkozy.RecordInduction.UpperPrime.JointRows.MiddleRange
