module

public import Supplement.SelectedMiddleCoherentProductProjection

/-! The full two-label core Z product has one literal-diagonal exceptional
functional. Removing its constant output leaves norm at most 25/√p on
arbitrary inputs. No mean-zero restriction on either field coordinate is used. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
open Finset Sarkozy.Cuts Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.L20Cap Sarkozy.Labellings
open Sarkozy.SpectralC.TwoLabel Sarkozy.PositiveRoots.CoherentFrame
variable {p : ℕ} [Fact p.Prime]

noncomputable def rawZ (S : Finset (Fin 4)) (F : ZMod p×ZMod p→ℝ) (C : CoreT (ZMod p)) :=
  ((fieldLaw p).product (fieldLaw p)).expect (fun z => coreFeature S C z.1*coreZKernel C.val z.2*F z)

noncomputable def literalMean (F : ZMod p×ZMod p→ℝ) := rad p*(fieldLaw p).expect (fun z => F (z,z))
noncomputable def zCoefficient (p : ℕ) (S : Finset (Fin 4)) := sig S/Real.sqrt 15*((p:ℝ)/(p-1))

omit [Fact p.Prime] in
theorem zCoefficient_abs (hp : 2^45≤p) (S : Finset (Fin 4)) : |zCoefficient p S| ≤ 26/100 := by
  have n : (2^45:ℝ) ≤ p := by exact_mod_cast hp
  have s : (387/100:ℝ)≤Real.sqrt 15 := (Real.le_sqrt (by norm_num) (by norm_num)).mpr (by norm_num)
  have r : (p:ℝ)/(p-1)≤1001/1000 := by rw [div_le_iff₀ (show 0<(p:ℝ)-1 by linarith)]; linarith only [n]
  rw [zCoefficient,abs_mul,abs_div,abs_coreSign,abs_of_nonneg (Real.sqrt_nonneg _),abs_of_nonneg (div_nonneg (Nat.cast_nonneg p) (by linarith only [n]))]
  calc _ ≤ 1/Real.sqrt 15*(1001/1000) := mul_le_mul_of_nonneg_left r (by positivity)
       _ ≤ _ := by rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity : (0:ℝ)<Real.sqrt 15)]; linarith

theorem rawZ_split (S : Finset (Fin 4)) (F : ZMod p×ZMod p→ℝ) (C : CoreT (ZMod p)) :
    let π := fieldLaw p
    rawZ S F C=rawZ S (both π π F) C+Sarkozy.SpectralC.starMean S C.val*
      recOp π (fun D : CoreT (ZMod p) => coreZKernel D.val) (meanLeft π (centerRight π F)) C := by
  intro π
  let U := coreFeature S C
  let V := coreZKernel C.val
  let m := meanLeft π (centerRight π F)
  have e (z s : ZMod p) : U z*V s*F (z,s)=U z*V s*both π π F (z,s)+U z*(V s*m s)+U z*(V s*meanRight π F z) := by
    dsimp only [both,centerLeft,centerRight,m]; ring
  unfold rawZ
  rw [FiniteLaw.expect_product,FiniteLaw.expect_product]
  change π.expect (fun z => π.expect (fun s => U z*V s*F (z,s)))=_
  simp only [e,FiniteLaw.expect_add,FiniteLaw.expect_const_mul,FiniteLaw.expect_mul_const]
  have k := coreZKernel_mean_zero C.val
  change π.expect V=0 at k
  rw [k]
  simp only [zero_mul,mul_zero,FiniteLaw.expect_const,add_zero]
  rw [show π.expect U=Sarkozy.SpectralC.starMean S C.val from starMean_expect_psi S C.val]
  rfl

private theorem literal_exception (S : Finset (Fin 4)) (F : ZMod p×ZMod p→ℝ) :
    let π := fieldLaw p
    rad p*coreZExceptional S (both π π F)=zCoefficient p S*literalMean F-
      (zCoefficient p S*rad p)*(π.product π).expect F := by
  intro π
  change rad p*((sig S/Real.sqrt 15)*((π.expect (fun z => both π π F (z,z)))/Real.sqrt ((p:ℝ)-1))*((p:ℝ)/Real.sqrt (p-1)))=_
  rw [diagonal_both]
  have pp : (1:ℝ)<p := by exact_mod_cast (Fact.out : p.Prime).one_lt
  have s := Real.sq_sqrt (show 0≤(p:ℝ)-1 by linarith)
  have ss : Real.sqrt ((p:ℝ)-1)≠0 := (Real.sqrt_pos.mpr (by linarith)).ne'
  dsimp only [literalMean,zCoefficient,π]
  field_simp [ss,ne_of_gt (sub_pos.mpr pp)]
  ring_nf at s ⊢
  rw [s]
  ring

theorem rawZ_residual (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    [Nonempty (CoreT (ZMod p))] (S : Finset (Fin 4)) (hS : 2≤S.card) (F : ZMod p×ZMod p→ℝ) :
    nrm coreLaw (fun C => rawZ S F C-zCoefficient p S*literalMean F) ≤
      (25*rad p)*nrm ((fieldLaw p).product (fieldLaw p)) F := by
  let π := fieldLaw p
  let μ := π.product π
  let B := both π π F
  let V := fun C : CoreT (ZMod p) => coreZKernel C.val
  let m := meanLeft π (centerRight π F)
  let g := fun C : CoreT (ZMod p) => Sarkozy.SpectralC.starMean S C.val
  have hr := (rad_pos (p:=p)).le
  have H := coreZProduct_physical_bound w four h3 (show 2^40≤p by omega) S hS B (both_row π π F) (both_col π π F)
  let E := fun C : CoreT (ZMod p) => μ.expect (fun z => (coreFeature S C z.1/rad p)*V C z.2*B z)-coreZExceptional S B
  have h₁ : nrm coreLaw E ≤ 22*nrm μ F := H.trans (mul_le_mul_of_nonneg_left (both_norm π π F) (by norm_num))
  have hm := (meanLeft_norm π π (centerRight π F)).trans (centerRight_norm π π F)
  have gv (C : CoreT (ZMod p)) : |g C| ≤ (201/100)*rad p :=
    core_starMean_le_cap w (by omega) (card_pos.mp (by omega : 0<S.card)) C
  have h₂ := (nrm_mul_le coreLaw g (recOp π V m) (by positivity : 0≤(201/100)*rad p) gv).trans
    (mul_le_mul_of_nonneg_left ((coreZKernel_norm_full w h3 (by omega) m).trans
      (mul_le_mul_of_nonneg_left hm (by norm_num))) (by positivity))
  have h₃ : |(zCoefficient p S*rad p)*μ.expect F| ≤ ((26/100)*rad p)*nrm μ F := by
    rw [abs_mul,abs_mul,abs_of_nonneg hr]
    exact mul_le_mul (mul_le_mul_of_nonneg_right (zCoefficient_abs hp S) hr) (Cuts.abs_expect_le_nrm μ F)
      (abs_nonneg _) (by positivity)
  have e (C : CoreT (ZMod p)) : rawZ S F C-zCoefficient p S*literalMean F=
      rad p*E C+g C*recOp π V m C+(-(zCoefficient p S*rad p)*μ.expect F) := by
    have r : rad p*μ.expect (fun z => (coreFeature S C z.1/rad p)*V C z.2*B z)=rawZ S B C := by
      rw [←FiniteLaw.expect_const_mul]; apply μ.expect_congr; intro z
      dsimp only [V]; field_simp [(rad_pos (p:=p)).ne']
    rw [rawZ_split S F C]
    dsimp only [E]; rw [mul_sub,r]
    have h := literal_exception S F
    change rad p*coreZExceptional S B=_ at h
    change rawZ S B C+g C*recOp π V m C-_=_
    rw [h]; ring
  simp_rw [e]
  apply (nrm_add_le _ _ _).trans
  apply (add_le_add (nrm_add_le _ _ _) le_rfl).trans
  have cn (v : ℝ) : nrm coreLaw (fun _ : CoreT (ZMod p) => v)=|v| := by
    simp only [nrm,ip,FiniteLaw.expect_const,←sq,Real.sqrt_sq_eq_abs]
  rw [nrm_smul,abs_of_nonneg hr,cn]
  simp only [neg_mul,abs_neg]
  apply (add_le_add (add_le_add (mul_le_mul_of_nonneg_left h₁ hr) h₂) h₃).trans
  change _ ≤ _*nrm μ F
  nlinarith only [mul_nonneg hr (nrm_nonneg μ F)]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent.Expansion
