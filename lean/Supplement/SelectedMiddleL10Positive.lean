module

public import Supplement.SelectedMiddleL10Character
public import Supplement.SelectedMiddleL10Density

/-! The selected positive cap of the physical one-layer chamber operator
on all 33 middle pieces. -/
@[expose] public section

namespace Sarkozy.RecordInduction.MiddleRoot.L10.Coarse
open Finset Sarkozy.Labellings Sarkozy.PartV Sarkozy.MiddlePrimeInputs Sarkozy.InfluenceGlue
open scoped InnerProductSpace

private noncomputable def labels (F : Type) : Triple F ≃ (Half → F) :=
  Equiv.arrowCongr (ordMid .l10) (Equiv.refl F)

private theorem read_at {F : Type} (x : Triple F) (k : Fin 3) : labels F x (v k) = x k :=
  congrArg x ((ordMid .l10).symm_apply_apply k)

private theorem values {F : Type} [DecidableEq F] (x : Triple F) : univ.image (labels F x) = univ.image x := by
  ext a
  constructor
  · intro h
    obtain ⟨u,_,rfl⟩ := mem_image.mp h
    obtain ⟨j,rfl⟩ := (ordMid .l10).surjective u
    exact mem_image.mpr ⟨j,mem_univ _,(read_at x j).symm⟩
  · intro h
    obtain ⟨i,_,rfl⟩ := mem_image.mp h
    exact mem_image.mpr ⟨v i,mem_univ _,read_at x i⟩

variable {p : ℕ} [Fact p.Prime]

private noncomputable def sign (p : ℕ) [Fact p.Prime] (i j : Fin 3) : ZMod p := Spectral.sgnF cut (v i) (v j)

private theorem product_physical (x y : Triple (ZMod p)) :
    SpectralD.Cx.prodKer cut (labels _ x) (labels _ y) = crossProduct (sign p) x y := by
  have h0 : edge 1 0 ∉ ({edge 0 1,edge 2 1,edge 1 2} : Finset Edge) := by decide +kernel
  have h1 : edge 0 1 ∉ ({edge 2 1,edge 1 2} : Finset Edge) := by decide +kernel
  have h2 : edge 2 1 ∉ ({edge 1 2} : Finset Edge) := by decide +kernel
  rw [SpectralD.Cx.prodKer,physical_edges,prod_insert h0,prod_insert h1,prod_insert h2,prod_singleton]
  simp only [read_at,crossProduct,edgeChar,sign]
  ring

private theorem hard_physical (hp : p ≠ 2) (x y : Triple (ZMod p)) :
    16 * cut.cutK (labels _ x) (labels _ y) = crossProduct (sign p) x y - collision (sign p) x y := by
  have h := SpectralD.Cx.cutK_expansion cut hp (labels _ x) (labels _ y)
  rw [show cut.crossPairs.card = 4 by decide +kernel,SpectralD.Cx.collKer,values,values,product_physical] at h
  norm_num only [collision,show (2:ℝ)^4=16 by norm_num] at h ⊢
  exact h

private theorem form_counting (hne : (injLabellings (ZMod p) cut.G).Nonempty)
    (u : EuclideanSpace ℝ (Half → ZMod p)) (horth : ⟪Spectral.cutOne cut hne,u⟫_ℝ=0)
    (hp : p ≠ 2) (h3 : p%4=3) :
    |SpectralD.Cx.Z0 cut hne * ⟪u,Spectral.cutOp cut hne u⟫_ℝ| ≤
      ((15*Real.sqrt p+144)*(p:ℝ)^2) * (((injLabellings (ZMod p) cut.halfGraph).card:ℝ)⁻¹ * ‖u‖^2) := by
  let μ := cut.halfLaw hne
  let e := labels (ZMod p)
  let g := fun x : Triple (ZMod p) => Real.sqrt (μ.weight (e x))*u.ofLp (e x)
  have hzero : ∑ x,g x=0 := by
    rw [EuclideanSpace.inner_eq_star_dotProduct] at horth
    simp only [Spectral.cutOne,l2Map_ofLp,mul_one,dotProduct,star_trivial] at horth
    exact (e.sum_comp (fun y => Real.sqrt (μ.weight y)*u.ofLp y)).trans (by simpa only [μ,mul_comm] using horth)
  have norm : SignedDecomp.nrm g * SignedDecomp.nrm g ≤ ((injLabellings (ZMod p) cut.halfGraph).card:ℝ)⁻¹*‖u‖^2 := by
    rw [SignedDecomp.nrm,Real.mul_self_sqrt (sum_nonneg fun _ _ => sq_nonneg _),EuclideanSpace.real_norm_sq_eq,mul_sum]
    change ∑ x, (Real.sqrt (μ.weight (e x))*u.ofLp (e x))^2 ≤ _
    rw [e.sum_comp (fun y => (Real.sqrt (μ.weight y)*u.ofLp y)^2)]
    refine sum_le_sum fun y _ => ?_
    rw [mul_pow,Real.sq_sqrt (μ.nonneg y)]
    apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
    change (if y ∈ injLabellings (ZMod p) cut.halfGraph then 1/(_ : ℝ) else 0) ≤ _
    split_ifs
    · exact le_of_eq (one_div _)
    · positivity
  have transport (K : (Half → ZMod p) → (Half → ZMod p) → ℝ) :
      ∑ x, ∑ y, K (e x) (e y) = ∑ x,∑ y,K x y := by
    simp only [e.sum_comp (fun z => _)]
    exact e.sum_comp (fun x => ∑ y,K x y)
  have form : SpectralD.Cx.Z0 cut hne * ⟪u,Spectral.cutOp cut hne u⟫_ℝ =
      ∑ x,∑ y,g x*(16*cut.cutK (e x) (e y))*g y := by
    rw [Spectral.cutOp,Spectral.inner_kernelOp,SpectralD.Cx.Z0,show cut.crossPairs.card = 4 by decide +kernel]
    dsimp only [g]
    rw [transport (fun x y => √(μ.weight x)*u.ofLp x*(16*cut.cutK x y)*(√(μ.weight y)*u.ofLp y))]
    simp only [mul_sum]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    dsimp only [μ]
    have hZ := cut.cutZ_pos hne
    field_simp
    ring
  have hC := collision_form (sign p) g g
  have hM := product_form (F:=ZMod p) (by rwa [ZMod.ringChar_zmod_n]) (by rwa [ZMod.card]) (sign p) g g
  rw [ZMod.card] at hC hM
  have split : (∑ x,∑ y,g x*(16*cut.cutK (e x) (e y))*g y) =
      (∑ x,∑ y,g x*(crossProduct (sign p) x y-1)*g y) - (∑ x,∑ y,g x * collision (sign p) x y * g y) := by
    have h1 : ∑ x,∑ y, g x*g y = 0 := by simp_rw [← mul_sum,hzero,mul_zero,sum_const_zero]
    rw [← sub_zero (∑ x,∑ y,g x*(16*cut.cutK (e x) (e y))*g y),← h1]
    simp only [← sum_sub_distrib]
    refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
    rw [hard_physical hp]
    ring
  rw [form,split]
  refine (abs_sub _ _).trans ((add_le_add hM hC).trans ?_)
  calc _ = ((15*Real.sqrt p+144)*(p:ℝ)^2)*(SignedDecomp.nrm g * SignedDecomp.nrm g) := by ring
       _ ≤ _ := mul_le_mul_of_nonneg_left norm (by positivity)

private theorem support_scalar {q : ℝ} (hq : 100 ≤ q) :
    q^3/3 * (q^2*(q-1)/2) ≤ 16*((((q-1)*(q+1)/8)^2)*q*(q-9)) := by
  let a := q-100
  have ha : 0 ≤ a := by dsimp [a]; linarith
  rw [show q = a+100 by dsimp [a]; ring]
  apply sub_nonneg.mp
  ring_nf
  positivity

private theorem effective_support (hp : 100 ≤ p) (h3 : p%4=3) (hne : (injLabellings (ZMod p) cut.G).Nonempty) :
    (p:ℝ)^3/3 ≤ SpectralD.Cx.Z0 cut hne * ((injLabellings (ZMod p) cut.halfGraph).card:ℝ) := by
  obtain ⟨hH,hF⟩ := Triangles.physical_counts (show 9 ≤ p by omega) h3
  have hpos : (0:ℝ) < (injLabellings (ZMod p) cut.halfGraph).card := Nat.cast_pos.mpr (card_pos.mpr (cut.half_nonempty hne))
  unfold SpectralD.Cx.Z0
  rw [show cut.crossPairs.card = 4 by decide +kernel,cut.cutZ_eq]
  have h := (mul_le_mul_of_nonneg_left hH (by positivity : 0 ≤ (p:ℝ)^3/3)).trans
    ((support_scalar (by exact_mod_cast hp)).trans (mul_le_mul_of_nonneg_left hF (by norm_num)))
  field_simp at h ⊢
  nlinarith only [h]

/-- Every centered test of the scaled and normalized physical L10
operator has absolute quadratic form at most a tenth of its squared norm. -/
theorem centered_compression (hp : 2^24 ≤ p) (h3 : p%4=3)
    (hne : (injLabellings (ZMod p) cut.G).Nonempty)
    (u : EuclideanSpace ℝ (Half → ZMod p)) (hu : ⟪Spectral.cutOne cut hne,u⟫_ℝ=0) :
    |⟪u,Spectral.cutOp cut hne u⟫_ℝ| ≤ (1/10)*‖u‖^2 := by
  let H : ℝ := (injLabellings (ZMod p) cut.halfGraph).card
  let Z := SpectralD.Cx.Z0 cut hne
  have hpR : (16777216:ℝ) ≤ p := by exact_mod_cast hp
  have hp0 : 0 ≤ (p:ℝ) := Nat.cast_nonneg _
  have hH : 0 < H := Nat.cast_pos.mpr (card_pos.mpr (cut.half_nonempty hne))
  have hZ : 0 < Z := by dsimp [Z,SpectralD.Cx.Z0]; positivity [cut.cutZ_pos hne]
  have hroot : 4096 ≤ Real.sqrt (p:ℝ) := (Real.le_sqrt (by norm_num) hp0).mpr (by linarith)
  have hs : Real.sqrt (p:ℝ) ≤ (p:ℝ)/4096 := by
    nlinarith only [Real.sq_sqrt hp0,mul_le_mul_of_nonneg_right hroot (Real.sqrt_nonneg (p:ℝ))]
  have hsmall : 15*Real.sqrt (p:ℝ)+144 ≤ (p:ℝ)/30 := by linarith only [hpR,hs]
  have hsup := effective_support (show 100 ≤ p by omega) h3 hne
  have hprice : ((15*Real.sqrt (p:ℝ)+144)*p^2)*H⁻¹ ≤ Z/10 := by
    rw [← div_eq_mul_inv,div_le_iff₀ hH]
    have h := mul_le_mul_of_nonneg_right hsmall (sq_nonneg (p:ℝ))
    change (p:ℝ)^3/3 ≤ Z*H at hsup
    nlinarith only [h,hsup]
  have h := form_counting hne u hu (by omega) h3
  rw [abs_mul,abs_of_pos hZ] at h
  apply le_of_mul_le_mul_left _ hZ
  change Z*|⟪u,Spectral.cutOp cut hne u⟫_ℝ| ≤ _
  calc _ ≤ _ := h
       _ = (((15*Real.sqrt (p:ℝ)+144)*p^2)*H⁻¹)*‖u‖^2 := by ring
       _ ≤ (Z/10)*‖u‖^2 := mul_le_mul_of_nonneg_right hprice (sq_nonneg _)
       _ = _ := by ring

/-- The published positive cap of the physical one-layer middle chamber
operator at all 33 selected rows, under Weil alone. -/
theorem selected_positive (i : Fin 33) (hp : pieceStart i ≤ p) (h3 : p%4=3) (w : WeilBound (ZMod p)) :
    MiddleCertificates.CutUpper (p:=p) cut (params i .one).B :=
  positive_of_centered i hp h3 w (centered_compression ((pieceStart_ge i).trans hp) h3)

end Sarkozy.RecordInduction.MiddleRoot.L10.Coarse
