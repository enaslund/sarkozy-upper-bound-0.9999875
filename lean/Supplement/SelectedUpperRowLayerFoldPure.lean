module

public import Supplement.SelectedUpperRowLayerFoldStars

/-! The pure eighteen-edge star operator under the two pinned three-cycle laws. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
open Finset Sarkozy.FiveType Sarkozy.FiveType.Blocks Sarkozy.PartV
open Sarkozy.JointRows Sarkozy.JointRows.StarOps Sarkozy.Labellings
open Sarkozy.JointRows.PaleyGauss
open ReservedFold (unitLaw)
variable {p : ℕ} [Fact p.Prime]

theorem mform (hc : p%4=3) (u v : I→ZMod p→ℝ) (uS vT : Finset I→ZMod p→ℝ)
    (H : ∀(i :Fin 2) (j k : Fin 3),j≠k → ∀a,v (i,j) a*v (i,k) a=0) :
    |mForm D J (rowParityCoef (p:=p) D) J (coefB D) u uS v vT|≤Star.eStar (√5) (√6) *
      Real.sqrt (vectorNrm univ u^2+vectorNrm J uS^2)*Real.sqrt (vectorNrm univ v^2+vectorNrm J vT^2) := by
  let μ := FiniteLaw.uniform (ZMod p)
  let A := rowParityCoef (p:=p) D
  let B := coefB D
  have h1 := singleton hc u v H
  have hA i := ((arm_grams hc).1 i).le
  have hB i := ((arm_grams hc).2 i).le
  have hG : 0≤(6:ℝ) := by norm_num
  have hd : 0≤√(5:ℝ) := Real.sqrt_nonneg _
  have h2 : |∑ i, ∑ T ∈ J, A i T * ip μ (u i) (vT T)| ≤
      Real.sqrt 6 * vectorNrm univ u * vectorNrm J vT := by
    apply sum_form_gram univ J _ (fun i T => |A i T|) _ _ hG
      (fun _ _ => abs_nonneg _) (fun i _ => hA i)
    intro i _ T _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_ip_le μ (u i) (vT T))
      (abs_nonneg _)).trans_eq (by ring)
  have h3 : |∑ j, ∑ S ∈ J, B j S * ip μ (uS S) (v j)| ≤
      Real.sqrt 6 * vectorNrm univ v * vectorNrm J uS := by
    apply sum_form_gram univ J _ (fun j S => |B j S|) _ _ hG
      (fun _ _ => abs_nonneg _) (fun j _ => hB j)
    intro j _ S _
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left (abs_ip_le μ (uS S) (v j))
      (abs_nonneg _)).trans_eq (by ring)
  have ht : |mForm D J A J B u uS v vT| ≤
      √5 * vectorNrm univ u * vectorNrm univ v +
        Real.sqrt 6 * (vectorNrm univ u * vectorNrm J vT +
          vectorNrm J uS * vectorNrm univ v) := by
    unfold mForm
    have h12 := abs_add_le
      (∑ i, ∑ j, D i j * ip μ (u i) (paley p (v j)))
      (∑ i, ∑ T ∈ J, A i T * ip μ (u i) (vT T))
    have h123 := abs_add_le
      ((∑ i, ∑ j, D i j * ip μ (u i) (paley p (v j))) +
        ∑ i, ∑ T ∈ J, A i T * ip μ (u i) (vT T))
      (∑ j, ∑ S ∈ J, B j S * ip μ (uS S) (v j))
    change _ ≤ _ at h123
    dsimp only [unitLaw] at h1
    dsimp only [μ,A,B] at h2 h3 h12 h123 ⊢
    nlinarith
  exact ht.trans (Star.norm_matrix_two hd _ _ _ _)

theorem ustar_zero (ν : I→FiniteLaw (ZMod p)) (κ : ℝ) (f : (I→ZMod p)→ℝ) (i : I) (a : ZMod p)
    (h : (ν i).weight a=0) : featU ν κ f i a=0 := by
  unfold featU uStar FiniteLaw.expect
  rw [sum_eq_zero, mul_zero]
  intro x _
  by_cases q : x i=a
  · have z : (blockLaw ν).weight x=0 := by
      change (∏k,(ν k).weight (x k))=0
      exact prod_eq_zero (mem_univ i) (q ▸ h)
    rw [z,zero_mul]
  · simp [q]


noncomputable abbrev coord (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : LayerCycles.Y p)
    (hb : Function.Injective (fun v : I=>b v.1 v.2)) (i : I) := LayerCycles.coord hp h3 W b hb i.1 i.2

theorem pure (hp : 10^14≤p) (h3 : p%4=3) (W : WeilBound (ZMod p)) (b : LayerCycles.Y p)
    (hb : Function.Injective (fun v : I=>b v.1 v.2)) (f g : (I→ZMod p)→ℝ)
    (hf : (blockLaw (coord hp h3 W b hb)).expect f=0) (hg : (blockLaw (coord hp h3 W b hb)).expect g=0) :
    let ν := coord hp h3 W b hb
    |bform ν ν (pureKernel ν ν D J (rowParityCoef (p:=p) D) J (coefB D)) f g|≤
      (4001/1000)*(√(p:ℝ))⁻¹*Star.eStar (√5) (√6)*nrm (blockLaw ν) f*nrm (blockLaw ν) g := by
  let ν := coord hp h3 W b hb
  let κ : ℝ := 4001/1000
  have hκ : 0<κ := by norm_num [κ]
  have disj (i : Fin 2) (j k : Fin 3) (ne : j≠k) (t : ZMod p) :
      featU ν κ g (i,j) t*featU ν κ g (i,k) t=0 := by
    by_cases h : (ν (i,j)).weight t=0
    · rw [ustar_zero ν κ g (i,j) t h,zero_mul]
    · rw [ustar_zero ν κ g (i,k) t (LayerCycles.no_overlap hp h3 W b hb i j k ne t h),mul_zero]
  have hdens (i : I) (a : ZMod p) : (ν i).weight a ≤ κ/p := LayerCycles.coord_density hp h3 W b hb i.1 i.2 a
  have hd : 0≤√(5:ℝ) := Real.sqrt_nonneg _
  change |bform ν ν (pureKernel ν ν D J (rowParityCoef (p:=p) D) J (coefB D)) f g|≤_
  rw [pure_block_identity ν ν D J (rowParityCoef (p:=p) D) J (coefB D) hκ f g hf hg,abs_mul,
    abs_of_nonneg (by positivity : 0≤κ*(√(p:ℝ))⁻¹)]
  have h := mform h3 (featU ν κ f) (featU ν κ g) (featW ν κ f) (featW ν κ g) disj
  have hx : Real.sqrt (vectorNrm univ (featU ν κ f) ^ 2 +
      vectorNrm J (featW ν κ f) ^ 2) ≤ nrm (blockLaw ν) f := by
    apply Real.sqrt_le_sqrt
    simp only [vectorNrm_sq]
    exact featStar_norm_le_odd (by omega : p≠2) ν hκ hdens J (fun _ h=>mem_sets2.mp h) hf
  have hy : Real.sqrt (vectorNrm univ (featU ν κ g) ^ 2 +
      vectorNrm J (featW ν κ g) ^ 2) ≤ nrm (blockLaw ν) g := by
    apply Real.sqrt_le_sqrt
    simp only [vectorNrm_sq]
    exact featStar_norm_le_odd (by omega : p≠2) ν hκ hdens J (fun _ h=>mem_sets2.mp h) hg
  have hbound := h.trans (mul_le_mul
    (mul_le_mul_of_nonneg_left hx (Star.eStar_nonneg hd)) hy
    (Real.sqrt_nonneg _) (mul_nonneg (Star.eStar_nonneg hd) (FiveType.nrm_nonneg _ _)))
  exact (mul_le_mul_of_nonneg_left hbound (by positivity)).trans_eq (by ring)

end Sarkozy.RecordInduction.UpperPrime.JointRows.LayerFold
