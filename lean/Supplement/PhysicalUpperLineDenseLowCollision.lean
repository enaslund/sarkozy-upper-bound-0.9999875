module

public import Supplement.PhysicalUpperLineDenseHighCollision
public import Supplement.PhysicalUpperLineDensePivot
public import Supplement.PhysicalUpperSoftNineCollision

/-! Two-sided Schur collision prices on the actual 18-site old and
softened laws. Their full dependence on the prime is retained. -/
@[expose] public section
namespace Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
open Finset Sarkozy.Extraction Sarkozy.ExtractionK Sarkozy.SpectralD Sarkozy.SpectralC Sarkozy.PartV
open Sarkozy.SpectralD.StarMatrix Sarkozy.Labellings Sarkozy.Recentering Sarkozy.Cuts Sarkozy.InfluenceGlue Sarkozy.UpperComparison
open WeakExtraction (collisionPart)
open scoped InnerProductSpace
set_option maxRecDepth 30000
set_option maxHeartbeats 5000000
def incidence (D : Insertion.Coeff) (i j : I) : ℤ := if D i j=0 then 0 else 1

noncomputable def collSum (k : Bool) (σ : I → I → ℤ) : ℕ :=
  ∑ i,∑ j, 2^(collisionR σ i - (if j∈rowsN σ i then 1 else 0) + rowsMg (halfGraph k) σ j i)

def collGeometry (k : Bool) (D : Insertion.Coeff) (cap : ℕ) : Prop :=
  (∀ i j, |D i j|≤1) ∧
  ∀ dir : Bool, let s := if dir then skT (incidence D) else incidence D
    (∀ i, degree k i+collisionR s i≤9) ∧ collSum k s≤cap

noncomputable instance (k : Bool) (D : Insertion.Coeff) (cap : ℕ) : Decidable (collGeometry k D cap) := by
  unfold collGeometry
  infer_instance

theorem old_geometry : ∀ s,collGeometry s (original s) 12960 := by decide +kernel

theorem new_geometry : ∀ v a,collGeometry (isRL v) (component v a) (if isRL v then 17856 else 14592) := by decide +kernel

variable {p : ℕ} [Fact p.Prime]

omit [Fact p.Prime] in
private theorem overlap (x y : I → ZMod p) : 1≤collisionCommon x y ↔ ¬∀ i j,x i≠y j := by
  change 0<(univ.image x ∩ univ.image y).card ↔ _
  rw [card_pos]
  simp only [Finset.Nonempty,mem_inter,mem_image,mem_univ,true_and,not_forall,not_not]
  constructor
  · rintro ⟨_,⟨i,rfl⟩,j,h⟩
    exact ⟨i,j,h.symm⟩
  · rintro ⟨i,j,h⟩
    exact ⟨x i,⟨i,rfl⟩,j,h.symm⟩

theorem physical_collision (D : Insertion.Coeff) (x y : I → ZMod p) :
    collisionPart D x y=skCollKerColl (incidence D) (fun e => (D e.1 e.2:ℝ)) x y := by
  unfold collisionPart skCollKerColl
  by_cases dis : ∀ i j,x i≠y j
  · rw [ite_eq_left dis,ite_eq_right (fun h => (overlap x y).mp h dis)]
  rw [ite_eq_right dis,ite_eq_left ((overlap x y).mpr dis)]
  unfold softKer
  have hsub : collisionCross (incidence D) ⊆ univ := subset_univ _
  calc _ = ∏ e ∈ collisionCross (incidence D),(1+(D e.1 e.2:ℝ)*chiRe (y e.2-x e.1)) := by
             apply (prod_subset hsub ?_).symm
             intro e _ hn
             have hd : D e.1 e.2=0 := by simpa [collisionCross,incidence] using hn
             simp [hd]
       _ = _ := by
             apply prod_congr rfl
             intro e he
             have hd : D e.1 e.2≠0 := by simpa [collisionCross,incidence] using he
             simp [incidence,hd,chiRe]

theorem half_error {p : ℕ} (hp : 2^47≤p) (k : Bool) (i : I) :
    coarseError (degree k i) p 18 ≤ 1/300000 := by
  apply (coarseError_mono (by norm_num) (degree_le k i)).trans
  rw [coarseError_eq]
  have r := UpperPrime.FE.rate (show 2^46≤p by omega)
  have r2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) r 2
  norm_num at r r2 ⊢
  linarith

private theorem all_error {p : ℕ} (hp : 2^47≤p) {d : ℕ} (hd : d≤9) :
    coarseError d p 36 ≤ 1/3500 := by
  apply (coarseError_mono (by norm_num) hd).trans
  rw [coarseError_eq]
  have r := UpperPrime.FE.rate (show 2^46≤p by omega)
  have r2 := pow_le_pow_left₀ (inv_nonneg.mpr (Real.sqrt_nonneg p)) r 2
  norm_num at r r2 ⊢
  linarith

theorem natural_price {p : ℕ} (hp : 2^47≤p) (k : Bool) (σ : I → I → ℤ) {a : ℕ} (ha : a≤17856)
    (degreeBound : ∀ i, degree k i+collisionR σ i≤9) (total : collSum k σ≤a) :
    0 ≤ collisionDnat (halfGraph k) σ p 18 ∧ collisionDnat (halfGraph k) σ p 18 ≤ ((a:ℝ)+120)/p := by
  have hpR : (140737488355328:ℝ)≤p := by exact_mod_cast hp
  have hp0 : 0<(p:ℝ) := by linarith
  have aR : (a:ℝ)≤17856 := by exact_mod_cast ha
  have hL : (299999/300000:ℝ)^18 ≤ collisionLint (halfGraph k) p 18 := by
    calc _ = ∏ _i : I,(299999/300000:ℝ) := by simp [div_pow]
         _ ≤ _ := prod_le_prod₀ (fun _ _ => by norm_num) fun i _ => by
           change _ ≤ 1-coarseError (degree k i) p 18
           linarith [half_error hp k i]
  have hU : collisionUps (halfGraph k) σ p 18 ≤ (3501/3500:ℝ)^18 := by
    calc _ ≤ ∏ _i : I,(3501/3500:ℝ) := by
           apply prod_le_prod₀
           · intro i _
             exact add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
           · intro i _
             change 1+coarseError (degree k i+collisionR σ i) p (2*(18:ℝ))≤_
             norm_num only [show 2*(18:ℝ)=36 by norm_num]
             linarith [all_error hp (degreeBound i)]
         _ = _ := by simp [div_pow]
  have hL0 : 0<collisionLint (halfGraph k) p 18 := lt_of_lt_of_le (by norm_num) hL
  have ratio : collisionUps (halfGraph k) σ p 18 / collisionLint (halfGraph k) p 18 ≤ 1006/1000 := by
    apply (div_le_iff₀ hL0).mpr
    norm_num at hU hL
    linarith
  let A := ∑ i,∑ j,collisionA (halfGraph k) σ i j
  have hA : A≤(a:ℝ) := by
    unfold A collisionA
    exact_mod_cast total
  have hA0 : 0≤A := sum_nonneg fun _ _ => sum_nonneg fun _ _ => by unfold collisionA; positivity
  have hd : collisionDeltaPlus (halfGraph k)≤4 := Finset.sup_le fun i _ => degree_le k i
  have hs : Real.sqrt 2^collisionDeltaPlus (halfGraph k)≤16 :=
    ((pow_le_pow_left₀ (Real.sqrt_nonneg _) (by norm_num : Real.sqrt 2≤(2:ℝ)) _).trans
      (pow_le_pow_right₀ (by norm_num) hd)).trans (by norm_num)
  let X := collisionXi (halfGraph k) σ (p:ℝ)
  have hx0 : 0≤X := mul_nonneg (mul_nonneg (by positivity) (inv_nonneg.mpr hp0.le)) hA0
  have hx : X≤285696/(p:ℝ) := by
    calc X ≤ 16*(p:ℝ)⁻¹*17856 := mul_le_mul (mul_le_mul_of_nonneg_right hs (inv_nonneg.mpr hp0.le)) (hA.trans aR) hA0 (by positivity)
         _ = _ := by ring
  have hx1 : X≤1 := hx.trans ((div_le_one hp0).mpr (by linarith))
  have hex : Real.exp X-1-X≤(1/10)/(p:ℝ) := by
    apply (exp_remainder_le_square hx0 hx1).trans ((pow_le_pow_left₀ hx0 hx 2).trans _)
    field_simp
    linarith
  have hex0 : 0≤Real.exp X-1-X := by linarith [Real.add_one_le_exp X]
  change 0≤_ * ((p:ℝ)⁻¹*A+(Real.exp X-1-X)) ∧ _* ((p:ℝ)⁻¹*A+(Real.exp X-1-X))≤_
  constructor
  · apply mul_nonneg _ (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) hA0) hex0)
    apply div_nonneg _ hL0.le
    exact prod_nonneg fun _ _ => add_nonneg zero_le_one (coarseError_nonneg (by positivity) _)
  · apply (mul_le_mul ratio (add_le_add (mul_le_mul_of_nonneg_left hA (inv_nonneg.mpr hp0.le)) hex)
        (add_nonneg (mul_nonneg (inv_nonneg.mpr hp0.le) hA0) hex0) (by norm_num)).trans
    field_simp
    linarith

variable {k : Bool}
theorem collision_form (hp : 2^47≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (hn : (injLabellings (ZMod p) (G k)).Nonempty) (D : Insertion.Coeff) {a : ℕ}
    (ha : a≤17856) (geom : collGeometry k D a) (f g : (I → ZMod p) → ℝ) :
    |kernelForm (halfLaw hn) (halfLaw hn) (collisionPart D) f g| ≤ (((a:ℝ)+120)/p)*nrm (halfLaw hn) f*nrm (halfLaw hn) g := by
  let μ := halfLaw hn
  let σ := incidence D
  let K := skCollKerColl (F:=ZMod p) σ (fun e => (D e.1 e.2:ℝ))
  let b := ((a:ℝ)+120)/p
  obtain ⟨dd,sh⟩ := geom
  have h₀ := natural_price hp k σ ha (sh false).1 (sh false).2
  have h₁ := natural_price hp k (skT σ) ha (sh true).1 (sh true).2
  have nn : 0≤b := by dsimp [b]; positivity
  have hs (i j : I) : σ i j≠0 → (σ i j:ZMod p)≠0 := by
    dsimp [σ,incidence]
    split <;> simp
  have hν : quadraticChar (ZMod p) ((-1:ℤ):ZMod p)= -1 := by
    simp only [Int.cast_neg,Int.cast_one]
    have h := Overlap.chiRe_neg_one (by omega : p≠2) h3
    unfold chiRe at h
    exact_mod_cast h
  have hop := sk_soft_collision_two_sided w (halfGraph k) σ hs (chart_nonempty hn)
    (n:=18) (by simp [I]) (fun i => by rw [ZMod.card]; exact (half_error hp k i).trans_lt (by norm_num))
    (fun e => (D e.1 e.2:ℝ)) (fun e => by exact_mod_cast dd e.1 e.2) hν
  rw [ZMod.card] at hop
  have bound := (Real.sqrt_le_sqrt (mul_le_mul h₀.2 h₁.2 h₁.1 nn)).trans_eq (Real.sqrt_mul_self nn)
  have op := Cx.kernelOp_norm_le_of_opBound (halfGraph k) (chart_nonempty hn) K nn (hop.mono (Real.sqrt_nonneg _) bound) (l2Map μ g)
  have normEq (s : (I → ZMod p) → ℝ) : ‖l2Map μ s‖=nrm μ s := by
    rw [norm_l2Map]
    simp only [nrm,Recentering.ip,pow_two]
  rw [show collisionPart (p:=p) D=K from funext fun x => funext (physical_collision D x),
      ←Spectral.inner_l2Map_kernelOp]
  apply (abs_real_inner_le_norm _ _).trans
  apply (mul_le_mul_of_nonneg_left op (norm_nonneg _)).trans_eq
  rw [normEq,normEq]
  ring


end Sarkozy.RecordInduction.UpperRepair.DenseMerge.Low
