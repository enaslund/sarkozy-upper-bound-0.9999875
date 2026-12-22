module

public import Supplement.SelectedMiddleCoherentNonstarBound

/-! The leading 39-trace matrix on the conditioned chamber, and the exact
separation of the two remaining signed error forms from that matrix. -/
@[expose] public section
namespace Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
open Finset Sarkozy.Cuts Sarkozy.L20Cap Sarkozy.Recentering Sarkozy.PositiveRoots Sarkozy.Labellings
open Sarkozy.PositiveRoots.CoherentFrame Sarkozy.SpectralD.StarMatrix

variable {p : ℕ} [Fact p.Prime]

noncomputable abbrev leadingPrice : ℝ := 541674864/100000000
noncomputable def lead (x y : Full p) := leadingKernel t (labels x) (labels y)
noncomputable def linearError (x y : Full p) := (Ksoft x y-1)*H x y
noncomputable def chargedError (x y : Full p) := 2*t*linearError x y-weightedColl x y

theorem star_chart (x y : Fin 6→ZMod p) : softStarPart D20 x y=starPart6 x y := by
  unfold starPart6
  rw [crossD_eq_D20]
  rfl

theorem charge_identity (x y : Full p) : num x y =
    mainMass + mainMass*lead x y + mainMass*nonstar x y + t^2*covK x y + chargedError x y := by
  unfold num lead leadingKernel nonstar covK chargedError linearError weightedColl W
  rw [star_chart,K0_eq]
  have h : mainMass*CoherentParameters.strength t = 2*t := by norm_num [mainMass,CoherentParameters.strength,CoherentParameters.mass,eta,t,sigma]
  change _=mainMass+mainMass*(starPart6 (labels x) (labels y)+CoherentParameters.strength t*H x y)+_+_+_
  rw [mul_add mainMass (starPart6 _ _) _,←mul_assoc mainMass (CoherentParameters.strength t) _,h]
  simp only [mainMass]
  ring

variable [Nonempty (CoreT (ZMod p))] [Nonempty (PairT (ZMod p))]

theorem leading_lower (hp : 4096≤p) (h3 : p%4=3) (w : WeilBound (ZMod p))
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    -(rad p*leadingPrice*(1+434*rad p))*nrm (halfLaw h6) f^2 ≤ kernelForm (halfLaw h6) (halfLaw h6) lead f f := by
  let hn := injLabellings_G6_nonempty (F:=ZMod p) h6
  let μ := halfLaw (F:=ZMod p) h6
  let φ (z : Fin 6→ZMod p) := if h : z ∈ injLabellings (ZMod p) G6 then f (toHalf z h) else 0
  have e (x : Full p) (hx : Avoid x) : φ (labels x)=f x := by simp [φ,(labels_mem x).mpr hx,toHalf_labels]
  have cent : (graphLaw G6 hn).expect φ=0 := by
    rw [graphLaw_eq_halfLaw h6 hn,←hf]; exact halfLaw_expect_congr h6 e
  have A := selected_leading_real_lower w hp h3 hn φ cent
  have nn : (graphLaw G6 hn).expect (fun z => φ z^2)=nrm μ f^2 := by
    rw [graphLaw_eq_halfLaw h6 hn,nrm_sq_expect]
    exact halfLaw_expect_congr h6 (fun x hx => congrArg (fun a : ℝ => a^2) (e x hx))
  have ff : kernelForm (graphLaw G6 hn) (graphLaw G6 hn) (leadingKernel t) φ φ=kernelForm μ μ lead f f := by
    rw [kernelForm_apply,kernelForm_apply,graphLaw_eq_halfLaw h6 hn]
    refine halfLaw_expect_congr h6 fun x hx => ?_
    rw [e x hx,graphLaw_eq_halfLaw h6 hn]
    congr 1
    exact halfLaw_expect_congr h6 fun y hy => by rw [e y hy]; rfl
  exact (show _ from by rw [←nn,←ff]; exact A)

theorem covariance_26401 (hp : 2^45≤p) (h3 : p%4=3) (w : WeilBound (ZMod p)) (four : Target.FourCycle)
    (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) :
    |kernelForm (halfLaw h6) (halfLaw h6) covK f f| ≤ (26401*(p:ℝ)⁻¹)*nrm (halfLaw h6) f^2 := by
  have b := coherent_covariance_actual_26400 w four h3 (by omega : 2^40 ≤ p) f
  apply b.trans
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  have pp : (1000000000:ℝ)≤p := by exact_mod_cast (show 1000000000≤p by omega)
  have dp : 0<((p:ℝ)-4)*((p:ℝ)-5) := mul_pos (by linarith only [pp]) (by linarith only [pp])
  have sharp : privateCompression p ≤ 26401/26400 := by
    unfold privateCompression; rw [div_le_iff₀ dp]
    nlinarith only [mul_le_mul_of_nonneg_right pp (Nat.cast_nonneg p),pp]
  linarith only [mul_le_mul_of_nonneg_left sharp (show 0 ≤ 26400*(p:ℝ)⁻¹ by positivity)]

theorem charged_form (h6 : 6 ≤ Fintype.card (ZMod p)) (f : Full p→ℝ) (hf : (halfLaw h6).expect f=0) :
    let μ := halfLaw h6
    kernelForm μ μ num f f=mainMass*kernelForm μ μ lead f f+mainMass*kernelForm μ μ nonstar f f+
      t^2*kernelForm μ μ covK f f+kernelForm μ μ chargedError f f := by
  let μ := halfLaw (F:=ZMod p) h6
  let first := fun (x y : Full p) => (mainMass+mainMass*lead x y+mainMass*nonstar x y)
  have e : (num (p:=p))=fun x y => 1*first x y+t^2*covK x y+1*chargedError x y := by
    funext x y; rw [charge_identity]; simp only [one_mul]; rfl
  have e' : first=fun x y => mainMass*(1:ℝ)+mainMass*lead x y+mainMass*nonstar x y := by simp only [mul_one]; rfl
  have zero : kernelForm μ μ (fun _ _ => (1:ℝ)) f f=0 := by
    rw [kernelForm_apply]; simp only [one_mul]
    change μ.expect (fun x => f x*μ.expect f)=0
    rw [show μ.expect f=0 from hf]; simp only [mul_zero,FiniteLaw.expect_const]
  dsimp only
  rw [e,kernelForm_add3,one_mul,one_mul,e',kernelForm_add3,zero,mul_zero,zero_add]

end Sarkozy.RecordInduction.MiddleRoot.L20.Tilted.Coherent
