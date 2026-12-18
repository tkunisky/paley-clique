/-
Copyright (c) 2026 Dmitriy Kunisky and contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Paley.Tree.VertexFiberCert
public import Paley.Tree.InnerBranchCert
public import Paley.Tree.FreeProductProjection
public import Paley.Quartet.SpectralTransferBridge
import Paley.Arithmetic.LegendreHasse
import Paley.Spectral.ProjectiveChart
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-!
# Dilation and semicircle certificates

The same precision matrix works for both laws. The integral check concerns the
real part of the piecewise linear outer witness on the rational chart.
The last section treats the normalized frame state and its logarithmic moment bound.
-/

public section

set_option linter.mathlibStandardSet true

noncomputable section

namespace Paley.Tree

open Matrix MeasureTheory Real Quartet Filter
open scoped RealInnerProductSpace Matrix.Norms.Elementwise Topology

namespace Degree8

/-- The scale of the cubic law in the dilation argument. -/
@[expose] def scale : ℝ := 1497 / 1000

theorem variance_lt_scale_sq : 1 + 9 * √3 / (4 * π) < scale ^ 2 :=
  outer_root_variance_lt.trans (by norm_num [scale])

theorem radius_le_scale : 2 ≤ scale * √2 := by
  have hs : 0 < scale := by norm_num [scale]
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
  norm_num [scale]

theorem dilation_forcing_margin :
    26 / 10000000 < (3 / 4 + 2 * (eta / scale)) * (66605 / 100000) ^ 2 +
      (lam + gam / scale) * (66605 / 100000) - z := by
  norm_num [scale, eta, gam, lam, z]

theorem semi_forcing_margin :
    22997 / 100000000 < (3 / 4 + 2 * (eta : ℝ)) * (64180 / 100000) ^ 2 +
      (lam + (gam : ℝ)) * (64180 / 100000) - z := by
  norm_num [eta, gam, lam, z]

/-- The positive branch has half of the total mass. -/
@[expose] def branchMeasure : Measure ℝ :=
  (volume.restrict (Set.Ioc 0 1)).withDensity
    (fun x => ENNReal.ofReal (6 * √3 / π * rootWeight x))

@[expose] def rightCoord (x : ℝ) := rootRight x / scale

/-- Push the branch density forward by both choices of sign. -/
@[expose] def dilationLaw : Measure ℝ :=
  branchMeasure.map rightCoord + branchMeasure.map (-rightCoord)

private lemma right_cont : Continuous rightCoord := by
  unfold rightCoord rootRight
  exact (Continuous.div (by fun_prop) (by fun_prop) (fun x => by positivity)).div_const _

private lemma branch_integral (f : ℝ → ℝ) :
    (∫ x, f x ∂branchMeasure) =
      6 * √3 / π * ∫ x in (0 : ℝ)..1, rootWeight x * f x := by
  have hm : Measurable rootWeight := by unfold rootWeight rootProb rootRight rootLeft; fun_prop
  rw [branchMeasure, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top), intervalIntegral.integral_of_le zero_le_one,
    ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hw : 0 ≤ rootWeight x := by
    rw [rootWeight, rootProb_eq ⟨hx.1.le, hx.2⟩]
    have hx' : 0 ≤ 3 - x ^ 2 := by nlinarith [hx.1, hx.2]
    have := hx.1
    positivity
  rw [smul_eq_mul, ENNReal.toReal_ofReal (by positivity), mul_assoc]

private lemma branch_mass : branchMeasure Set.univ = ENNReal.ofReal (1 / 2) := by
  have he := branch_integral (fun _ => 1)
  simp only [integral_const, smul_eq_mul, mul_one, measureReal_def] at he
  have ht := outer_root_mass
  rw [intervalIntegral.integral_const_mul] at ht
  have hm : (branchMeasure Set.univ).toReal = 1 / 2 := by linarith
  rw [← hm, ENNReal.ofReal_toReal]
  exact fun h => by rw [h, ENNReal.toReal_top] at hm; norm_num at hm

instance : IsFiniteMeasure branchMeasure where
  measure_univ_lt_top := by rw [branch_mass]; exact ENNReal.ofReal_lt_top

instance : IsProbabilityMeasure dilationLaw where
  measure_univ := by
    rw [dilationLaw, add_apply, Measure.map_apply right_cont.measurable .univ,
      Measure.map_apply right_cont.neg.measurable .univ, Set.preimage_univ, Set.preimage_univ,
      branch_mass, ← ENNReal.ofReal_add (by norm_num) (by norm_num)]
    norm_num

theorem dilation_symmetric : dilationLaw.map (fun x => -x) = dilationLaw := by
  rw [dilationLaw, Measure.map_add _ _ (by fun_prop),
    Measure.map_map (by fun_prop) right_cont.measurable,
    Measure.map_map (by fun_prop) right_cont.neg.measurable, add_comm]
  simp [Function.comp_def, Pi.neg_def]

private lemma right_bound : ∀ᵐ x ∂branchMeasure, rightCoord x ^ 2 ≤ 2 := by
  apply (withDensity_absolutelyContinuous _ _).ae_le
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
  have hh := rootRight_mem (x := x) ⟨hx.1.le, hx.2⟩
  have hs : 0 < scale := by norm_num [scale]
  have ht : rightCoord x ≤ √2 := by
    rw [rightCoord, div_le_iff₀ hs, mul_comm]
    exact hh.2.trans radius_le_scale
  exact (sq_le_sq₀ (div_nonneg (by linarith [hh.1]) hs.le) (by positivity)).mpr ht |>.trans
    (Real.sq_sqrt (by norm_num)).le

theorem dilation_support : ∀ᵐ x ∂dilationLaw, x ^ 2 ≤ 2 := by
  rw [dilationLaw, ae_add_measure_iff]
  constructor
  · exact ae_map_iff right_cont.measurable.aemeasurable (by measurability) |>.mpr right_bound
  · rw [ae_map_iff right_cont.neg.measurable.aemeasurable (by measurability)]
    simpa only [Pi.neg_apply, neg_sq] using right_bound

theorem dilation_variance :
    (∫ x, x ^ 2 ∂dilationLaw) = (1 + 9 * √3 / (4 * π)) / scale ^ 2 := by
  have hi : Integrable (fun x : ℝ => x ^ 2) dilationLaw :=
    Integrable.mono' (integrable_const 2) (by fun_prop) (by
      simpa [Real.norm_eq_abs] using dilation_support)
  rw [dilationLaw, integrable_add_measure] at hi
  rw [dilationLaw, integral_add_measure hi.1 hi.2,
    integral_map right_cont.measurable.aemeasurable (by fun_prop),
    integral_map right_cont.neg.measurable.aemeasurable (by fun_prop)]
  simp only [Pi.neg_apply, neg_sq, branch_integral, rightCoord, div_pow, ← mul_div_assoc,
    intervalIntegral.integral_div, ← outer_root_variance_eq, mul_assoc (2 : ℝ),
    intervalIntegral.integral_const_mul]
  ring

theorem dilation_variance_le : (∫ x, x ^ 2 ∂dilationLaw) ≤ 1 := by
  rw [dilation_variance, div_le_iff₀ (by norm_num [scale] : 0 < scale ^ 2), one_mul]
  exact variance_lt_scale_sq.le

theorem dilation_scalar_cauchy (t : ℝ) :
    (∫ x, (1 + t ^ 2 - t * x)⁻¹ ∂dilationLaw) ≤ 1 :=
  cor_matrix_scalar_cauchy dilation_symmetric dilation_support dilation_variance_le t

/-! ## The outer witness on the rational chart -/

/-- Each row gives the first diagonal, real and imaginary cross terms and second diagonal. -/
abbrev Sample := ℕ × ℕ × ℕ × ℕ

@[expose] def precision : ℕ := 1000000000

@[expose] def rows0 : List Sample := [
  (5406646010, 88917127, 0, 23511547),
  (5406521503, 88912934, 0, 23510589),
  (5406148042, 88900356, 0, 23507715),
  (5405525813, 88879403, 0, 23502928),
  (5404655120, 88850088, 0, 23496229),
  (5403536394, 88812429, 0, 23487622),
  (5402170183, 88766450, 0, 23477110),
  (5400557157, 88712180, 0, 23464699),
  (5398698109, 88649655, 0, 23450394),
  (5396593947, 88578914, 0, 23434203),
  (5394245698, 88500001, 0, 23416133),
  (5391654507, 88412966, 0, 23396192),
  (5388821632, 88317865, 0, 23374390),
  (5385748445, 88214757, 0, 23350737),
  (5382436431, 88103706, 0, 23325244),
  (5378887185, 87984782, 0, 23297923),
  (5375102407, 87858058, 0, 23268788),
  (5371083908, 87723613, 0, 23237850),
  (5366833598, 87581529, 0, 23205125),
  (5362353491, 87431894, 0, 23170627),
  (5357645700, 87274797, 0, 23134373),
  (5352712434, 87110335, 0, 23096379),
  (5347555997, 86938606, 0, 23056662),
  (5342178783, 86759713, 0, 23015240),
  (5336583274, 86573763, 0, 22972131),
  (5330772041, 86380864, 0, 22927356),
  (5324747733, 86181130, 0, 22880932),
  (5318513084, 85974676, 0, 22832882),
  (5312070899, 85761623, 0, 22783226),
  (5305424063, 85542092, 0, 22731985),
  (5298575525, 85316207, 0, 22679182),
  (5291528307, 85084096, 0, 22624839),
  (5284285492, 84845888, 0, 22568980),
  (5276850224, 84601715, 0, 22511628),
  (5269225705, 84351711, 0, 22452806),
  (5261415191, 84096011, 0, 22392540),
  (5253421992, 83834752, 0, 22330854),
  (5245249460, 83568073, 0, 22267774),
  (5236900997, 83296115, 0, 22203324),
  (5228380042, 83019019, 0, 22137531),
  (5219690076, 82736927, 0, 22070421),
  (5210834610, 82449983, 0, 22002020),
  (5201817190, 82158330, 0, 21932356),
  (5192641389, 81862115, 0, 21861454),
  (5183310805, 81561481, 0, 21789341),
  (5173829057, 81256574, 0, 21716046),
  (5164199785, 80947541, 0, 21641596),
  (5154426643, 80634526, 0, 21566018),
  (5144513298, 80317676, 0, 21489339),
  (5134463428, 79997135, 0, 21411588),
  (5124280715, 79673049, 0, 21332792),
  (5113968850, 79345563, 0, 21252980),
  (5103531520, 79014819, 0, 21172179),
  (5092972415, 78680961, 0, 21090416),
  (5082295218, 78344131, 0, 21007721),
  (5071503606, 78004471, 0, 20924120),
  (5060601249, 77662120, 0, 20839642),
  (5049591803, 77317218, 0, 20754314),
  (5038478912, 76969902, 0, 20668164),
  (5027266202, 76620309, 0, 20581219),
  (5015957282, 76268574, 0, 20493507),
  (5004555742, 75914830, 0, 20405056),
  (4993065146, 75559208, 0, 20315892),
  (4981489037, 75201839, 0, 20226042),
  (4969830930, 74842851, 0, 20135533),
  (4958094312, 74482370, 0, 20044391),
  (4946282641, 74120521, 0, 19952644),
  (4934399343, 73757427, 0, 19860318),
  (4922447812, 73393208, 0, 19767437),
  (4910431406, 73027982, 0, 19674028),
  (4898353449, 72661867, 0, 19580117),
  (4886217227, 72294976, 0, 19485728),
  (4874025987, 71927422, 0, 19390887),
  (4861782937, 71559315, 0, 19295618),
  (4849491246, 71190761, 0, 19199946),
  (4837154039, 70821867, 0, 19103894),
  (4824774400, 70452737, 0, 19007486),
  (4812355370, 70083469, 0, 18910746),
  (4799899943, 69714165, 0, 18813698),
  (4787411072, 69344918, 0, 18716363),
  (4774891661, 68975824, 0, 18618764),
  (4762344571, 68606974, 0, 18520923),
  (4749772615, 68238458, 0, 18422863),
  (4737178557, 67870361, 0, 18324605),
  (4724565116, 67502769, 0, 18226169),
  (4711934962, 67135764, 0, 18127577),
  (4699290718, 66769426, 0, 18028848),
  (4686634957, 66403833, 0, 17930004),
  (4673970204, 66039059, 0, 17831064),
  (4661298935, 65675178, 0, 17732047),
  (4648623579, 65312260, 0, 17632972),
  (4635946513, 64950375, 0, 17533858),
  (4623270069, 64589588, 0, 17434723),
  (4610596527, 64229964, 0, 17335585),
  (4597928119, 63871564, 0, 17236461),
  (4585267030, 63514449, 0, 17137370)]

@[expose] def rows96 : List Sample := [
  (4572615395, 63158676, 0, 17038327),
  (4559975302, 62804300, 0, 16939349),
  (4547348791, 62451375, 0, 16840453),
  (4534737852, 62099953, 0, 16741653),
  (4522144432, 61750083, 0, 16642967),
  (4509570428, 61401813, 0, 16544408),
  (4497017690, 61055188, 0, 16445991),
  (4484488024, 60710252, 0, 16347731),
  (4471983189, 60367047, 0, 16249642),
  (4459504898, 60025612, 0, 16151738),
  (4447054819, 59685987, 0, 16054031),
  (4434634578, 59348207, 0, 15956535),
  (4422245755, 59012307, 0, 15859263),
  (4409889886, 58678320, 0, 15762227),
  (4397568466, 58346278, 0, 15665439),
  (4385282945, 58016210, 0, 15568911),
  (4373034735, 57688145, 0, 15472654),
  (4360825202, 57362109, 0, 15376680),
  (4348655676, 57038127, 0, 15280998),
  (4336527444, 56716224, 0, 15185620),
  (4324441754, 56396420, 0, 15090556),
  (4312399816, 56078738, 0, 14995815),
  (4300402800, 55763197, 0, 14901408),
  (4288451841, 55449814, 0, 14807343),
  (4276548033, 55138608, 0, 14713629),
  (4264692438, 54829592, 0, 14620276),
  (4252886080, 54522783, 0, 14527292),
  (4241129947, 54218193, 0, 14434684),
  (4229424993, 53915834, 0, 14342461),
  (4217772139, 53615718, 0, 14250631),
  (4206172271, 53317853, 0, 14159200),
  (4194626245, 53022250, 0, 14068176),
  (4183134883, 52728916, 0, 13977566),
  (4171698974, 52437858, 0, 13887376),
  (4160319280, 52149082, 0, 13797614),
  (4148996529, 51862593, 0, 13708284),
  (4137731422, 51578395, 0, 13619393),
  (4126524630, 51296492, 0, 13530946),
  (4115376796, 51016885, 0, 13442950),
  (4104288533, 50739577, 0, 13355409),
  (4093260431, 50464568, 0, 13268328),
  (4082293050, 50191859, 0, 13181712),
  (4071386924, 49921449, 0, 13095566),
  (4060542564, 49653337, 0, 13009893),
  (4049760454, 49387521, 0, 12924699),
  (4039041053, 49123997, 0, 12839988),
  (4028384799, 48862764, 0, 12755762),
  (4017792103, 48603818, 0, 12672026),
  (4007263358, 48347153, 0, 12588783),
  (3996798930, 48092766, 0, 12506036),
  (3986399166, 47840650, 0, 12423789),
  (3976064393, 47590800, 0, 12342044),
  (3965794913, 47343210, 0, 12260805),
  (3955591012, 47097872, 0, 12180073),
  (3945452956, 46854779, 0, 12099851),
  (3935380988, 46613925, 0, 12020141),
  (3925375338, 46375299, 0, 11940946),
  (3915436213, 46138895, 0, 11862267),
  (3905563805, 45904703, 0, 11784107),
  (3895758287, 45672714, 0, 11706466),
  (3886019817, 45442919, 0, 11629346),
  (3876348535, 45215307, 0, 11552750),
  (3866744565, 44989868, 0, 11476677),
  (3857208018, 44766593, 0, 11401130),
  (3847738985, 44545470, 0, 11326109),
  (3838337548, 44326488, 0, 11251615),
  (3829003770, 44109637, 0, 11177648),
  (3819737702, 43894904, 0, 11104211),
  (3810539382, 43682279, 0, 11031302),
  (3801408833, 43471749, 0, 10958922),
  (3792346067, 43263302, 0, 10887072),
  (3783351083, 43056926, 0, 10815753),
  (3774423867, 42852610, 0, 10744963),
  (3765564394, 42650339, 0, 10674703),
  (3756772628, 42450102, 0, 10604973),
  (3748048520, 42251886, 0, 10535773),
  (3739392013, 42055677, 0, 10467102),
  (3730803037, 41861464, 0, 10398961),
  (3722281514, 41669232, 0, 10331348),
  (3713827354, 41478969, 0, 10264264),
  (3705440459, 41290660, 0, 10197706),
  (3697120721, 41104294, 0, 10131676),
  (3688868024, 40919855, 0, 10066172),
  (3680682243, 40737331, 0, 10001193),
  (3672563242, 40556709, 0, 9936738),
  (3664510882, 40377974, 0, 9872807),
  (3656525011, 40201112, 0, 9809398),
  (3648605472, 40026111, 0, 9746510),
  (3640752100, 39852956, 0, 9684142),
  (3632964723, 39681633, 0, 9622293),
  (3625243162, 39512129, 0, 9560961),
  (3617587232, 39344430, 0, 9500145),
  (3609996740, 39178522, 0, 9439844),
  (3602471488, 39014391, 0, 9380057),
  (3595011272, 38852023, 0, 9320780),
  (3587615881, 38691405, 0, 9262014)]

@[expose] def rows192 : List Sample := [
  (3580285100, 38532523, 0, 9203757),
  (3573018707, 38375363, 0, 9146006),
  (3565816476, 38219911, 0, 9088761),
  (3558678176, 38066153, 0, 9032019),
  (3551603570, 37914076, 0, 8975778),
  (3544592417, 37763666, 0, 8920038),
  (3537644473, 37614910, 0, 8864795),
  (3530759487, 37467793, 0, 8810048),
  (3523937205, 37322303, 0, 8755796),
  (3517177370, 37178425, 0, 8702035),
  (3510479721, 37036147, 0, 8648765),
  (3503843992, 36895454, 0, 8595983),
  (3497269915, 36756334, 0, 8543686),
  (3490757217, 36618773, 0, 8491874),
  (3484305624, 36482757, 0, 8440543),
  (3477914857, 36348274, 0, 8389692),
  (3471584635, 36215311, 0, 8339319),
  (3465314674, 36083854, 0, 8289421),
  (3459104688, 35953890, 0, 8239995),
  (3452954388, 35825407, 0, 8191041),
  (3446863483, 35698391, 0, 8142555),
  (3440831678, 35572830, 0, 8094536),
  (3434858678, 35448711, 0, 8046981),
  (3428944186, 35326021, 0, 7999887),
  (3423087901, 35204747, 0, 7953252),
  (3417289522, 35084878, 0, 7907075),
  (3411548747, 34966401, 0, 7861353),
  (3405865270, 34849303, 0, 7816082),
  (3400238785, 34733572, 0, 7771262),
  (3394668984, 34619195, 0, 7726889),
  (3389155560, 34506162, 0, 7682961),
  (3383698201, 34394459, 0, 7639476),
  (3378296597, 34284075, 0, 7596431),
  (3372950435, 34174997, 0, 7553824),
  (3367659404, 34067215, 0, 7511653),
  (3362423188, 33960716, 0, 7469914),
  (3357241473, 33855488, 0, 7428607),
  (3352113944, 33751521, 0, 7387727),
  (3347040286, 33648802, 0, 7347272),
  (3342020182, 33547320, 0, 7307241),
  (3337053315, 33447065, 0, 7267631),
  (3332139368, 33348024, 0, 7228439),
  (3327278025, 33250187, 0, 7189662),
  (3322468966, 33153542, 0, 7151299),
  (3317711876, 33058079, 0, 7113347),
  (3313006435, 32963787, 0, 7075803),
  (3308352327, 32870655, 0, 7038664),
  (3303749233, 32778673, 0, 7001930),
  (3299196836, 32687829, 0, 6965596),
  (3294694818, 32598113, 0, 6929660),
  (3290242863, 32509515, 0, 6894121),
  (3285840652, 32422025, 0, 6858974),
  (3281487870, 32335631, 0, 6824219),
  (3277184200, 32250325, 0, 6789853),
  (3272929327, 32166096, 0, 6755873),
  (3268722935, 32082934, 0, 6722276),
  (3264564708, 32000829, 0, 6689060),
  (3260454334, 31919771, 0, 6656224),
  (3256391497, 31839751, 0, 6623763),
  (3252375886, 31760759, 0, 6591677),
  (3248407188, 31682785, 0, 6559962),
  (3244485091, 31605820, 0, 6528615),
  (3240609285, 31529854, 0, 6497636),
  (3236779460, 31454879, 0, 6467021),
  (3232995306, 31380885, 0, 6436767),
  (3229256515, 31307862, 0, 6406873),
  (3225562780, 31235802, 0, 6377337),
  (3221913794, 31164696, 0, 6348154),
  (3218309253, 31094535, 0, 6319324),
  (3214748852, 31025310, 0, 6290844),
  (3211232287, 30957013, 0, 6262711),
  (3207759256, 30889634, 0, 6234924),
  (3204329459, 30823165, 0, 6207480),
  (3200942595, 30757598, 0, 6180376),
  (3197598364, 30692925, 0, 6153610),
  (3194296471, 30629136, 0, 6127180),
  (3191036617, 30566224, 0, 6101084),
  (3187818509, 30504181, 0, 6075319),
  (3184641851, 30442998, 0, 6049884),
  (3181506351, 30382668, 0, 6024775),
  (3178411718, 30323182, 0, 5999990),
  (3175357661, 30264533, 0, 5975528),
  (3172343892, 30206713, 0, 5951386),
  (3169370122, 30149714, 0, 5927561),
  (3166436067, 30093528, 0, 5904052),
  (3163541440, 30038149, 0, 5880857),
  (3160685960, 29983569, 0, 5857973),
  (3157869343, 29929779, 0, 5835397),
  (3155091309, 29876773, 0, 5813129),
  (3152351579, 29824545, 0, 5791165),
  (3149649875, 29773085, 0, 5769504),
  (3146985921, 29722388, 0, 5748143),
  (3144359442, 29672446, 0, 5727080),
  (3141770165, 29623252, 0, 5706313),
  (3139217818, 29574800, 0, 5685840),
  (3136702130, 29527082, 0, 5665659)]

@[expose] def rows288 : List Sample := [
  (3134222833, 29480092, 0, 5645768),
  (3131779660, 29433824, 0, 5626165),
  (3129372343, 29388269, 0, 5606847),
  (3127000620, 29343423, 0, 5587813),
  (3124664227, 29299278, 0, 5569061),
  (3122362903, 29255828, 0, 5550588),
  (3120096389, 29213067, 0, 5532393),
  (3117864425, 29170988, 0, 5514473),
  (3115666756, 29129585, 0, 5496827),
  (3113503126, 29088852, 0, 5479452),
  (3111373281, 29048783, 0, 5462347),
  (3109276971, 29009372, 0, 5445509),
  (3107213943, 28970613, 0, 5428937),
  (3105183950, 28932500, 0, 5412629),
  (3103186743, 28895026, 0, 5396583),
  (3101222078, 28858187, 0, 5380796),
  (3099289710, 28821977, 0, 5365268),
  (3097389396, 28786389, 0, 5349996),
  (3095520895, 28751418, 0, 5334978),
  (3093683968, 28717060, 0, 5320212),
  (3091878376, 28683307, 0, 5305697),
  (3090103884, 28650155, 0, 5291431),
  (3088360256, 28617598, 0, 5277411),
  (3086647259, 28585632, 0, 5263637),
  (3084964661, 28554250, 0, 5250105),
  (3083312233, 28523447, 0, 5236816),
  (3081689744, 28493219, 0, 5223765),
  (3080096969, 28463561, 0, 5210953),
  (3078533682, 28434466, 0, 5198377),
  (3076999658, 28405930, 0, 5186035),
  (3075494676, 28377949, 0, 5173926),
  (3074018513, 28350517, 0, 5162048),
  (3072570952, 28323629, 0, 5150399),
  (3071151773, 28297281, 0, 5138977),
  (3069760760, 28271468, 0, 5127782),
  (3068397699, 28246185, 0, 5116810),
  (3067062376, 28221428, 0, 5106061),
  (3065754579, 28197192, 0, 5095532),
  (3064474098, 28173472, 0, 5085223),
  (3063220724, 28150263, 0, 5075131),
  (3061994249, 28127563, 0, 5065256),
  (3060794467, 28105365, 0, 5055594),
  (3059621175, 28083666, 0, 5046145),
  (3058474168, 28062461, 0, 5036907),
  (3057353246, 28041746, 0, 5027879),
  (3056258209, 28021517, 0, 5019058),
  (3055188857, 28001769, 0, 5010444),
  (3054144993, 27982499, 0, 5002034),
  (3053126422, 27963702, 0, 4993828),
  (3052132949, 27945375, 0, 4985824),
  (3051164382, 27927513, 0, 4978020),
  (3050220529, 27910112, 0, 4970414),
  (3049301199, 27893169, 0, 4963006),
  (3048406204, 27876679, 0, 4955793),
  (3047535357, 27860639, 0, 4948775),
  (3046688472, 27845044, 0, 4941949),
  (3045865363, 27829892, 0, 4935314),
  (3045065849, 27815178, 0, 4928870),
  (3044289746, 27800898, 0, 4922614),
  (3043536875, 27787050, 0, 4916545),
  (3042807056, 27773629, 0, 4910661),
  (3042100112, 27760631, 0, 4904961),
  (3041415865, 27748054, 0, 4899445),
  (3040754141, 27735894, 0, 4894109),
  (3040114766, 27724147, 0, 4888954),
  (3039497567, 27712809, 0, 4883977),
  (3038902372, 27701879, 0, 4879178),
  (3038329012, 27691351, 0, 4874554),
  (3037777319, 27681223, 0, 4870105),
  (3037247124, 27671491, 0, 4865829),
  (3036738261, 27662153, 0, 4861725),
  (3036250565, 27653204, 0, 4857792),
  (3035783873, 27644642, 0, 4854028),
  (3035338021, 27636464, 0, 4850432),
  (3034912849, 27628666, 0, 4847002),
  (3034508197, 27621246, 0, 4843738),
  (3034123906, 27614200, 0, 4840638),
  (3033759817, 27607525, 0, 4837701),
  (3033415775, 27601219, 0, 4834926),
  (3033091624, 27595278, 0, 4832311),
  (3032787210, 27589699, 0, 4829855),
  (3032502380, 27584479, 0, 4827558),
  (3032236982, 27579616, 0, 4825417),
  (3031990866, 27575107, 0, 4823431),
  (3031763881, 27570949, 0, 4821600),
  (3031555880, 27567138, 0, 4819922),
  (3031366715, 27563673, 0, 4818396),
  (3031196240, 27560551, 0, 4817020),
  (3031044309, 27557768, 0, 4815794),
  (3030910780, 27555323, 0, 4814717),
  (3030795508, 27553212, 0, 4813787),
  (3030698353, 27551432, 0, 4813003),
  (3030619172, 27549982, 0, 4812364),
  (3030557828, 27548859, 0, 4811869),
  (3030514180, 27548060, 0, 4811517),
  (3030488091, 27547582, 0, 4811307)]

@[expose] def rows384 : List Sample := [
  (3030479425, 27547423, 0, 4811237)]

@[expose] def samples : List Sample := rows0 ++ rows96 ++ rows192 ++ rows288 ++ rows384

theorem samples_valid : samples.length = 385 ∧
    samples.all (fun r => 0 < r.1 && 0 < r.2.1 && r.2.2.1 == 0 && 0 < r.2.2.2) = true := by
  decide +kernel

@[expose] def value (j : Sample → ℕ) (i : ℕ) := j (samples[i]?.getD (0, 0, 0, 0))

/-- Unreduced fractions avoid a gcd at every step of the kernel check.
The signed correction corresponds to adding or subtracting the curvature allowance. -/
private def cellFrac (i L R : ℕ) (s : ℤ) : ℤ × ℕ :=
  let A : ℕ := 384 ^ 2 + i ^ 2
  let B : ℕ := 384 ^ 2 + (i + 1) ^ 2
  let T := 3 * s * A * B
  ((4 * 384 ^ 4 * (2 * (B : ℤ) + A) + T) * L + (4 * 384 ^ 4 * (B + 2 * (A : ℤ)) + T) * R,
    24 * 384 ^ 3 * A * B * precision)

private def plusFrac (a b : ℤ × ℕ) : ℤ × ℕ :=
  (a.1 * b.2 + b.1 * a.2, a.2 * b.2)

private def certSum (j : Sample → ℕ) (s : ℤ) (n : ℕ) : ℤ × ℕ :=
  Nat.rec (0, 1)
    (fun i q => plusFrac q (cellFrac i (value j i) (value j (i + 1)) s)) n

/-- The chart density before multiplication by the normalization factor. -/
@[expose] def density (t : ℝ) := (1 + t ^ 2)⁻¹

@[expose] def chord (a b L R t : ℝ) :=
  let u := (t - a) / (b - a)
  (1 - u) * L + u * R

@[expose] def w0 (a b : ℝ) :=
  (b - a) * ((2 * density a + density b) / 6 + (b - a) ^ 2 / 8)

@[expose] def w1 (a b : ℝ) :=
  (b - a) * ((density a + 2 * density b) / 6 + (b - a) ^ 2 / 8)

theorem density_deriv (t : ℝ) :
    HasDerivAt density (-(2 * t) / (1 + t ^ 2) ^ 2) t := by
  convert (((hasDerivAt_id' t).fun_pow 2).const_add 1).inv (by positivity) using 1
  · rfl
  · norm_num

theorem density_curvature (t : ℝ) :
    deriv (deriv density) t = (6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3 ∧
    |deriv (deriv density) t| ≤ 2 := by
  have he : deriv density = fun t => -(2 * t) / (1 + t ^ 2) ^ 2 :=
    funext fun u => (density_deriv u).deriv
  rw [he]
  have hd := hasDerivAt_id' t
  have hd' : HasDerivAt (fun t => -(2 * t) / (1 + t ^ 2) ^ 2)
      ((6 * t ^ 2 - 2) / (1 + t ^ 2) ^ 3) t := by
    convert ((hd.const_mul 2).fun_neg).fun_div (((hd.fun_pow 2).const_add 1).fun_pow 2)
      (by positivity) using 1
    norm_num
    field_simp
    ring
  rw [hd'.deriv, abs_le, le_div_iff₀ (by positivity), div_le_iff₀ (by positivity)]
  refine ⟨rfl, ?_, ?_⟩ <;> linarith only [sq_nonneg t, sq_nonneg (t ^ 2), sq_nonneg (t ^ 3)]

private lemma density_cont : Continuous density :=
  Continuous.inv₀ (by fun_prop) (fun x => by positivity)

private lemma chord_cont (a b L R : ℝ) : Continuous (chord a b L R) := by
  unfold chord
  fun_prop

private lemma chord_error {a b t : ℝ} (ha : 0 ≤ a) (hab : a < b) (ht : t ∈ Set.Icc a b) :
    |density t - chord a b (density a) (density b) t| ≤ (t - a) * (b - t) := by
  let D := (1 + a ^ 2) * (1 + b ^ 2) * (1 + t ^ 2)
  have hD : 0 < D := by unfold D; positivity
  have h : density t - chord a b (density a) (density b) t =
      (t - a) * (b - t) * ((1 - a * b - (a + b) * t) / D) := by
    have := sub_pos.mpr hab
    unfold chord density D
    dsimp only
    field_simp
    ring
  have hn : 1 + a ^ 2 + b ^ 2 + t ^ 2 ≤ D := by
    unfold D
    nlinarith only [sq_nonneg (a * b), sq_nonneg (a * t), sq_nonneg (b * t),
      sq_nonneg (a * b * t)]
  have hq : |(1 - a * b - (a + b) * t) / D| ≤ 1 := by
    rw [abs_le, le_div_iff₀ hD, div_le_iff₀ hD]
    have hb := ha.trans hab.le
    constructor
    · linarith only [hn, sq_nonneg (a - b), sq_nonneg (b - t), sq_nonneg (a - t)]
    · linarith only [hn, sq_nonneg a, sq_nonneg b, sq_nonneg t, mul_nonneg ha hb,
        mul_nonneg (add_nonneg ha hb) (ha.trans ht.1)]
  have hp := mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
  rw [h, abs_mul, abs_of_nonneg hp]
  exact mul_le_of_le_one_right hp hq

private lemma cubic_integral {a b : ℝ} (hab : a < b) (A B C D : ℝ) :
    (∫ t in a..b, let u := (t - a) / (b - a); A + B * u + C * u ^ 2 + D * u ^ 3) =
      (b - a) * (A + B / 2 + C / 3 + D / 4) := by
  let u := fun t => (t - a) / (b - a)
  let F := fun t => (b - a) * (A * u t + B / 2 * u t ^ 2 + C / 3 * u t ^ 3 + D / 4 * u t ^ 4)
  have h := sub_pos.mpr hab
  have hd (t : ℝ) (_ : t ∈ Set.uIcc a b) :
      HasDerivAt F (A + B * u t + C * u t ^ 2 + D * u t ^ 3) t := by
    have hu : HasDerivAt u (1 / (b - a)) t :=
      ((hasDerivAt_id' t).sub_const a).div_const _
    convert ((((hu.const_mul A).fun_add ((hu.fun_pow 2).const_mul (B / 2))).fun_add
      ((hu.fun_pow 3).const_mul (C / 3))).fun_add
        ((hu.fun_pow 4).const_mul (D / 4))).const_mul (b - a) using 1
    field_simp
    ring
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    (Continuous.intervalIntegrable (by unfold u; fun_prop) _ _)]
  simp [F, u, div_self h.ne']

private lemma product_integral {a b : ℝ} (hab : a < b) (x y L R : ℝ) :
    (∫ t in a..b, chord a b x y t * chord a b L R t) =
      (b - a) / 6 * ((2 * x + y) * L + (x + 2 * y) * R) := by
  refine (intervalIntegral.integral_congr ?_).trans
    ((cubic_integral hab (x * L) (x * R + y * L - 2 * x * L) ((y - x) * (R - L)) 0).trans ?_)
  · intro t _
    simp only [chord]
    ring
  · ring

private lemma error_integral {a b : ℝ} (hab : a < b) (L R : ℝ) :
    (∫ t in a..b, (t - a) * (b - t) * chord a b L R t) =
      (b - a) ^ 3 / 12 * (L + R) := by
  let h := (b - a) ^ 2
  refine (intervalIntegral.integral_congr ?_).trans
    ((cubic_integral hab 0 (h * L) (h * (R - 2 * L)) (h * (L - R))).trans ?_)
  · intro t _
    have := sub_pos.mpr hab
    simp only [chord, h]
    field_simp
    ring
  · unfold h
    ring

/-- Integrating the pointwise interpolation remainder against each barycentric
coordinate gives the two-sided constant 1/12, including for signed samples. -/
theorem quadrature_error {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (L R : ℝ) :
    |(∫ t in a..b, density t * chord a b L R t) -
      (b - a) / 6 * ((2 * density a + density b) * L + (density a + 2 * density b) * R)| ≤
        (b - a) ^ 3 / 12 * (|L| + |R|) := by
  rcases hab.eq_or_lt with rfl | h
  · simp
  have hc := chord_cont a b L R
  have hf : Continuous (fun t => density t * chord a b L R t) := density_cont.mul hc
  have hg : Continuous (fun t => chord a b (density a) (density b) t * chord a b L R t) :=
    (chord_cont a b (density a) (density b)).mul hc
  rw [← product_integral h, ← intervalIntegral.integral_sub (hf.intervalIntegrable _ _)
    (hg.intervalIntegrable _ _), ← error_integral h]
  refine (intervalIntegral.abs_integral_le_integral_abs hab).trans ?_
  apply intervalIntegral.integral_mono_on hab
    ((hf.sub hg).abs.intervalIntegrable _ _)
    ((Continuous.mul (by fun_prop) (chord_cont a b |L| |R|)).intervalIntegrable _ _)
  intro t ht
  have hu := div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab)
  have hv := sub_nonneg.mpr ((div_le_one (sub_pos.mpr h)).mpr (sub_le_sub ht.2 (le_refl a)))
  simp only [Pi.sub_apply, Pi.mul_apply]
  rw [← sub_mul, abs_mul]
  apply mul_le_mul (chord_error ha h ht) _ (abs_nonneg _)
    (mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2))
  simp only [chord]
  exact (abs_add_le _ _).trans_eq (by rw [abs_mul, abs_mul, abs_of_nonneg hv, abs_of_nonneg hu])

theorem quadrature_upper {a b L R : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hL : 0 ≤ L) (hR : 0 ≤ R) :
    (∫ t in a..b, density t * chord a b L R t) ≤ w0 a b * L + w1 a b * R := by
  have h := (abs_le.mp (quadrature_error ha hab L R)).2
  rw [abs_of_nonneg hL, abs_of_nonneg hR] at h
  unfold w0 w1
  linarith only [h, mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) 3) (add_nonneg hL hR)]

@[expose] def knot (i : ℕ) : ℝ := i / 384

@[expose] def ordinate (j : Sample → ℕ) (i : ℕ) : ℝ := value j i / (precision : ℝ)

/-- Piecewise affine interpolant of a column of the sample table. -/
@[expose] def interp (j : Sample → ℕ) :=
  piecewiseLinear (m := 383) (fun i => knot i.val) (fun i => ordinate j i.val)

private lemma knot_mono : StrictMono knot := by
  intro i k h
  unfold knot
  gcongr

private lemma on_cell (j : Sample → ℕ) {i : ℕ} (hi : i < 384) {t : ℝ}
    (ht : t ∈ Set.Icc (knot i) (knot (i + 1))) :
    interp j t = chord (knot i) (knot (i + 1)) (ordinate j i) (ordinate j (i + 1)) t := by
  have hm : StrictMono (fun i : Fin (383 + 2) => knot i.val) :=
    fun _ _ h => knot_mono h
  rw [interp, piecewiseLinear_on_cell _ hm ⟨i, hi⟩ ht]
  simp only [chord, cellLine, Fin.val_castSucc, Fin.val_succ]
  ring

private lemma interp_cont (j : Sample → ℕ) {i : ℕ} (hi : i < 384) :
    ContinuousOn (interp j) (Set.Icc (knot i) (knot (i + 1))) :=
  (chord_cont _ _ _ _).continuousOn.congr fun _ ht => on_cell j hi ht

private def realFrac (a : ℤ × ℕ) : ℝ := a.1 / (a.2 : ℝ)

private lemma cell_pos (i L R : ℕ) (s : ℤ) : 0 < (cellFrac i L R s).2 := by
  simp only [cellFrac, precision]
  positivity

private lemma plusFrac_eq {a b : ℤ × ℕ} (ha : 0 < a.2) (hb : 0 < b.2) :
    realFrac (plusFrac a b) = realFrac a + realFrac b := by
  simp only [realFrac, plusFrac]
  push_cast
  field_simp

private lemma cert_sum (j : Sample → ℕ) (s : ℤ) (n : ℕ) :
    0 < (certSum j s n).2 ∧ realFrac (certSum j s n) =
      ∑ i ∈ Finset.range n, realFrac (cellFrac i (value j i) (value j (i + 1)) s) := by
  induction n with
  | zero => simp [certSum, realFrac]
  | succ n ih =>
    let c := cellFrac n (value j n) (value j (n + 1)) s
    change 0 < (plusFrac (certSum j s n) c).2 ∧ realFrac (plusFrac (certSum j s n) c) = _
    exact ⟨Nat.mul_pos ih.1 (cell_pos ..), by
      rw [plusFrac_eq ih.1 (cell_pos ..), ih.2, Finset.sum_range_succ]⟩

private lemma cell_eq (i L R : ℕ) (s : ℤ) :
    realFrac (cellFrac i L R s) =
      let a := knot i
      let b := knot (i + 1)
      let l := L / (precision : ℝ)
      let r := R / (precision : ℝ)
      (b - a) / 6 * ((2 * density a + density b) * l + (density a + 2 * density b) * r) +
        s * (b - a) ^ 3 / 8 * (l + r) := by
  have hd (n : ℕ) : density (knot n) = 384 ^ 2 / (384 ^ 2 + (n : ℝ) ^ 2) := by
    unfold density knot
    field_simp
  have h : knot (i + 1) - knot i = 1 / 384 := by simp [knot]; ring
  simp only [h, hd, realFrac, cellFrac, precision]
  push_cast
  field_simp
  ring

@[expose] def entry (j : Sample → ℕ) := ∫ t in (0 : ℝ)..1, density t * interp j t

private lemma integral_signed_le (j : Sample → ℕ) {s : ℤ} (hs : s = 1 ∨ s = -1) :
    s * entry j ≤ s * realFrac (certSum j s 384) := by
  have hi (i : ℕ) (h : i < 384) :
      IntervalIntegrable (fun t => density t * interp j t) volume (knot i) (knot (i + 1)) :=
    (density_cont.continuousOn.mul (interp_cont j h)).intervalIntegrable_of_Icc
      (knot_mono.monotone (Nat.le_succ _))
  have ht := intervalIntegral.sum_integral_adjacent_intervals hi
  rw [show knot 0 = 0 by norm_num [knot], show knot 384 = 1 by norm_num [knot]] at ht
  rw [entry, ← ht, (cert_sum ..).2, Finset.mul_sum, Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi'
  have hi'' := Finset.mem_range.mp hi'
  have hab : knot i ≤ knot (i + 1) := knot_mono.monotone (Nat.le_succ i)
  have ha : 0 ≤ knot i := by unfold knot; positivity
  have hn (k : ℕ) : 0 ≤ ordinate j k := by unfold ordinate; positivity
  have he := quadrature_error ha hab (ordinate j i) (ordinate j (i + 1))
  rw [abs_of_nonneg (hn _), abs_of_nonneg (hn _), abs_le] at he
  have hp := mul_nonneg (pow_nonneg (sub_nonneg.mpr hab) 3) (add_nonneg (hn i) (hn (i + 1)))
  rw [intervalIntegral.integral_congr (g := fun t => density t *
    chord (knot i) (knot (i + 1)) (ordinate j i) (ordinate j (i + 1)) t) (by
      rw [Set.uIcc_of_le hab]
      exact fun _ ht => congrArg (density _ * ·) (on_cell j hi'' ht)), cell_eq]
  simp only [ordinate] at he hp ⊢
  rcases hs with rfl | rfl <;> push_cast <;> linarith only [he.1, he.2, hp]

@[expose] def firstCol : Sample → ℕ := Prod.fst
@[expose] def crossCol : Sample → ℕ := fun r => r.2.1
@[expose] def lastCol : Sample → ℕ := fun r => r.2.2.2

private lemma entry_lt (j : Sample → ℕ) (a b : ℕ) (hb : 0 < b)
    (h : (certSum j 1 384).1 * b < a * ((certSum j 1 384).2 : ℤ)) :
    entry j < (a : ℝ) / b := by
  have hu := integral_signed_le j (s := 1) (.inl rfl)
  simp only [Int.cast_one, one_mul, realFrac] at hu
  refine hu.trans_lt ((div_lt_div_iff₀ (by exact_mod_cast (cert_sum j 1 384).1)
    (by exact_mod_cast hb)).mpr ?_)
  exact_mod_cast h

private lemma lt_entry (j : Sample → ℕ) (a b : ℕ) (hb : 0 < b)
    (h : a * ((certSum j (-1) 384).2 : ℤ) < (certSum j (-1) 384).1 * b) :
    (a : ℝ) / b < entry j := by
  have hu := integral_signed_le j (s := -1) (.inr rfl)
  simp only [Int.cast_neg, Int.cast_one, neg_mul, one_mul, neg_le_neg_iff, realFrac] at hu
  refine lt_of_lt_of_le ((div_lt_div_iff₀ (by exact_mod_cast hb)
    (by exact_mod_cast (cert_sum j (-1) 384).1)).mpr ?_) hu
  exact_mod_cast h

set_option maxHeartbeats 4000000 in
-- Cross-multiply the upper estimate over all 384 cells, with no rounding.
private theorem firstUpper :
    let q := certSum firstCol 1 384
    q.1 * 100000 < 316635 * (q.2 : ℤ) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Cross-multiply the upper estimate over all 384 cells, with no rounding.
private theorem crossUpper :
    let q := certSum crossCol 1 384
    q.1 * 1000000 < 40180 * (q.2 : ℤ) := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Cross-multiply the lower estimate over all 384 cells, with no rounding.
private theorem crossLower :
    let q := certSum crossCol (-1) 384
    40179 * (q.2 : ℤ) < q.1 * 1000000 := by
  decide +kernel

set_option maxHeartbeats 4000000 in
-- Cross-multiply the upper estimate over all 384 cells, with no rounding.
private theorem lastUpper :
    let q := certSum lastCol 1 384
    q.1 * 10000000 < 100036 * (q.2 : ℤ) := by
  decide +kernel

/-- Independent upper and lower estimates control the square of the cross term. -/
theorem entry_bounds :
    entry firstCol < 316635 / 100000 ∧ entry crossCol < 40180 / 1000000 ∧
    40179 / 1000000 < entry crossCol ∧ entry lastCol < 100036 / 10000000 := by
  exact ⟨by exact_mod_cast entry_lt firstCol 316635 100000 (by decide) firstUpper,
    by exact_mod_cast entry_lt crossCol 40180 1000000 (by decide) crossUpper,
    by exact_mod_cast lt_entry crossCol 40179 1000000 (by decide) crossLower,
    by exact_mod_cast entry_lt lastCol 100036 10000000 (by decide) lastUpper⟩

@[expose] def d0 : ℝ := m0 - 4 / π * entry firstCol
@[expose] def d1 : ℝ := m1 - 4 / π * entry crossCol
@[expose] def d2 : ℝ := m2 - 4 / π * entry lastCol

theorem outer_determinant : 0 < d0 ∧ 0 < d2 ∧ 0 < d0 * d2 - d1 ^ 2 := by
  obtain ⟨h₀, h₁, h₁', h₂⟩ := entry_bounds
  have hπ := Real.pi_gt_d6
  have hπ' := Real.pi_lt_d6
  have ha : 76 / 10000 < d0 := by
    norm_num [d0, m0]
    field_simp
    linarith only [hπ, h₀]
  have hc : 36 / 1000000 < d2 := by
    norm_num [d2, m2]
    field_simp
    linarith only [hπ, h₂]
  have hb : |d1| < 17 / 100000 := by
    rw [abs_lt]
    norm_num [d1, m1]
    constructor <;> field_simp <;> linarith only [hπ, hπ', h₁, h₁']
  have ha' : 0 < d0 := by linarith
  have hc' : 0 < d2 := by linarith
  refine ⟨ha', hc', sub_pos.mpr ?_⟩
  rw [← sq_abs]
  exact (pow_lt_pow_left₀ hb (abs_nonneg _) (by decide : 2 ≠ 0)).trans
    ((by norm_num : (17 / 100000 : ℝ) ^ 2 < 76 / 10000 * (36 / 1000000)).trans
      (mul_lt_mul_of_pos_left hc (by norm_num) |>.trans (mul_lt_mul_of_pos_right ha hc')))

/-- Sylvester's criterion in the two source coordinates. -/
private lemma positive_pair {a b c : ℝ} (ha : 0 < a) (hd : 0 < a * c - b ^ 2) :
    (!![a, b; b, c] : Matrix (Fin 2) (Fin 2) ℝ).PosDef := by
  apply PosDef.of_dotProduct_mulVec_pos
  · rw [isHermitian_iff_isSymm]
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  intro v hv
  have hp : 0 < (a * v 0 + b * v 1) ^ 2 + (a * c - b ^ 2) * v 1 ^ 2 := by
    by_cases h : v 1 = 0
    · have hx : v 0 ≠ 0 := by
        intro he
        apply hv
        ext i
        fin_cases i
        · exact he
        · exact h
      simpa [h] using sq_pos_of_ne_zero (mul_ne_zero ha.ne' hx)
    · exact add_pos_of_nonneg_of_pos (sq_nonneg _) (mul_pos hd (sq_pos_of_ne_zero h))
  apply pos_of_mul_pos_right _ ha.le
  simp [star_trivial, mulVec, dotProduct, Fin.sum_univ_two]
  linarith only [hp]

abbrev PairMatrix := Matrix (Fin 2) (Fin 2) ℝ

@[expose] def outerMatrix : PairMatrix := !![m0, m1; m1, m2]

theorem outerMatrix_posDef : outerMatrix.PosDef := by
  obtain ⟨_, _, _, h, _, h', _⟩ := degree8_outer_params_valid
  exact positive_pair (by exact_mod_cast h) (sub_pos.mpr (by exact_mod_cast h'))

@[expose] def outerInterp (t : ℝ) : PairMatrix :=
  !![interp firstCol t, interp crossCol t; interp crossCol t, interp lastCol t]

private lemma interp_continuous (j : Sample → ℕ) :
    ContinuousOn (interp j) (Set.uIcc 0 1) := by
  have h (n : ℕ) (hn : n ≤ 384) : ContinuousOn (interp j) (Set.Icc 0 (knot n)) := by
    induction n with
    | zero => simp [knot]
    | succ n ih =>
      rw [← Set.Icc_union_Icc_eq_Icc (show 0 ≤ knot n by unfold knot; positivity)
        (knot_mono.monotone (Nat.le_succ n))]
      exact (ih (by omega)).union_of_isClosed (interp_cont j hn) isClosed_Icc isClosed_Icc
  simpa [knot, Set.uIcc_of_le zero_le_one] using h 384 le_rfl

private lemma pair_integral (a b c : ℝ → ℝ) (ha : ContinuousOn a (Set.uIcc 0 1))
    (hb : ContinuousOn b (Set.uIcc 0 1)) (hc : ContinuousOn c (Set.uIcc 0 1)) :
    (∫ t in (0 : ℝ)..1, density t • (!![a t, b t; b t, c t] : PairMatrix)) =
      !![∫ t in (0 : ℝ)..1, density t * a t, ∫ t in (0 : ℝ)..1, density t * b t;
        ∫ t in (0 : ℝ)..1, density t * b t, ∫ t in (0 : ℝ)..1, density t * c t] := by
  let F := fun t => density t • (!![a t, b t; b t, c t] : PairMatrix)
  have h : ContinuousOn F (Set.uIcc 0 1) := by
    apply density_cont.continuousOn.smul
    apply continuousOn_pi.2
    intro i
    apply continuousOn_pi.2
    intro j
    fin_cases i <;> fin_cases j
    · exact ha
    · exact hb
    · exact hb
    · exact hc
  have he (i j : Fin 2) :
      (∫ t in (0 : ℝ)..1, F t) i j = ∫ t in (0 : ℝ)..1, F t i j := by
    let L : PairMatrix →L[ℝ] ℝ :=
      { Matrix.entryLinearMap ℝ ℝ i j with
        cont := (continuous_apply j).comp (continuous_apply i) }
    exact (L.intervalIntegral_comp_comm h.intervalIntegrable).symm
  ext i j
  refine (he i j).trans ?_
  fin_cases i <;> fin_cases j <;> rfl

private lemma outer_integral_eq :
    (∫ t in (0 : ℝ)..1, density t • outerInterp t) =
      !![entry firstCol, entry crossCol; entry crossCol, entry lastCol] :=
  pair_integral _ _ _ (interp_continuous firstCol) (interp_continuous crossCol)
    (interp_continuous lastCol)

theorem outer_integrated_posDef :
    (outerMatrix - (4 / π) • (∫ t in (0 : ℝ)..1, density t • outerInterp t)).PosDef := by
  rw [outer_integral_eq]
  have he : outerMatrix - (4 / π) •
      (!![entry firstCol, entry crossCol; entry crossCol, entry lastCol] : PairMatrix) =
      !![d0, d1; d1, d2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> rfl
  rw [he]
  exact positive_pair outer_determinant.1 outer_determinant.2.2

/-! ## Model edges and the shifted trace transfer -/

section Transfer

open Spectral

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  {P₁ P₂ D₀ D₁ : H →L[ℝ] H} {Ainv : H → H} {Z : VertexAlgebra →ₐ[ℝ] (H →L[ℝ] H)}
  (h₁ : OrthoProj P₁) (h₂ : OrthoProj P₂)
  (hcover : ∀ x, ⟪x, (1 - P₂) x⟫ ≤ ⟪x, P₁ x⟫)
  (h₀ : SymOp D₀) (hd : SymOp D₁)
  (hp : PosOp (matrixPrecision z D₀ D₁ outerMatrix))
  (ha : ∀ x, matrixPrecision z D₀ D₁ outerMatrix (Ainv x) = x)
  (hinner : ∀ v : Column 2 H, let w := diagAct P₁ v
    ⟪sourceRow D₁ w, Ainv (sourceRow D₁ w)⟫ ≤
      ⟪w, matrixLift ((4 / π) • (∫ t in (0 : ℝ)..1, density t • outerInterp t)) w⟫)

include h₁ h₂ hcover h₀ hd hp ha hinner

/-- The remaining fiber hypothesis bounds the compressed inverse by the
integrated interpolant. The determinant check supplies its comparison with M. -/
theorem matrix_test
    (hlaw : ScalarCompression Z P₂ (fun f => ∫ x, f x ∂dilationLaw) ∨
      ScalarCompression Z P₂ (fun f => ∫ x in (-2 : ℝ)..2, semicircleDensity x * f x))
    (x : H) :
    ⟪x, D₀ x + Z vertexCoord (D₁ x) + D₁ (Z vertexCoord x)⟫ ≤ (z : ℝ) * ⟪x, x⟫ := by
  apply free_semicircle_matrix_test h₁ h₂ hcover outerMatrix_posDef h₀ hd hp ha
  · exact fun v => (hinner v).trans (matrixLift_le outer_integrated_posDef.posSemidef _)
  · exact hlaw.elim (fun h => .inr ⟨dilationLaw, inferInstance, dilation_symmetric,
      dilation_support, dilation_variance_le, h⟩) Or.inl

variable {e : ℝ}
  (hedge : IsLUB {r : ℝ | ∃ x : H, ⟪x, x⟫ = 1 ∧
    r = ⟪x, D₀ x + Z vertexCoord (D₁ x) + D₁ (Z vertexCoord x)⟫} e)

include hedge

theorem edge_le
    (hlaw : ScalarCompression Z P₂ (fun f => ∫ x, f x ∂dilationLaw) ∨
      ScalarCompression Z P₂ (fun f => ∫ x in (-2 : ℝ)..2, semicircleDensity x * f x)) :
    e ≤ z := by
  apply hedge.2
  rintro _ ⟨x, hx, rfl⟩
  simpa only [hx, mul_one] using matrix_test h₁ h₂ hcover h₀ hd hp ha hinner hlaw x

/-- Row 7 under the shifted trace comparison at an arbitrarily enlarged model edge
(`lem:lift`, allowing the finite-alphabet norm approximation before taking `p → ∞`). -/
theorem dilation_bound (hlaw : ScalarCompression Z P₂ (fun f => ∫ x, f x ∂dilationLaw))
    (hm : MellinUniformBound)
    (happrox : ∀ δ : ℝ, 0 < δ → ∃ M C : ℝ, 0 < M + (e + δ) ∧ 0 < C ∧
      (∀ (p : ℕ) [Fact p.Prime] (h : p % 4 = 1) (i : localSet (ZMod p)),
        -M ≤ (signOp_isHermitian (b := b) (lam := lam) (gam := gam / scale)
          (eta := eta / scale) h).eigenvalues i) ∧
      (∀ K : ℝ, 0 < K → ∃ N : ℕ,
        ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
          let k := ⌈K * log (log p)⌉₊
          ((M • 1 + signOp b lam (gam / scale) (eta / scale) p) ^ k).trace /
            (localSet (ZMod p)).card ≤ (M + (e + δ)) ^ k + C ^ k / √p)) :
    paleyCliqueConst < ((66605 / 100000 : ℝ) : EReal) := by
  have he := edge_le h₁ h₂ hcover h₀ hd hp ha hinner hedge (.inl hlaw)
  obtain ⟨M, C, hMe, hC, hlow, hupper⟩ := happrox (1 / 10 ^ 12) (by norm_num)
  have he' : e + 1 / 10 ^ 12 ≤ 393460531394 / 1000000000000 := by
    linarith [he, show (z : ℝ) + 1 / 10 ^ 12 = 393460531394 / 1000000000000 by norm_num [z]]
  apply dilation_bound_of_shifted_moments hm hMe hC he'
  · convert hlow using 1
    norm_num [b, lam, gam, eta, scale]
  · convert hupper using 1
    norm_num [b, lam, gam, eta, scale]

/-- Row 10 with the unscaled semicircular letter and the exact forcing margin. -/
theorem semi_bound {M C : ℝ}
    (hlaw : ScalarCompression Z P₂ (fun f => ∫ x in (-2 : ℝ)..2, semicircleDensity x * f x))
    (hm : MellinUniformBound) (hMe : 0 < M + e) (hC : 0 < C)
    (hlow : ∀ (p : ℕ) [Fact p.Prime] (h : p % 4 = 1) (i : localSet (ZMod p)),
      -M ≤ (signOp_isHermitian (b := b) (lam := lam) (gam := gam) (eta := eta) h).eigenvalues i)
    (hupper : ∀ K : ℝ, 0 < K → ∃ N : ℕ,
      ∀ (p : ℕ) [Fact p.Prime], N ≤ p → p % 4 = 1 →
        let k := ⌈K * log (log p)⌉₊
        ((M • 1 + signOp b lam gam eta p) ^ k).trace / (localSet (ZMod p)).card ≤
          (M + e) ^ k + C ^ k / √p) :
    paleyCliqueConst < ((64180 / 100000 : ℝ) : EReal) := by
  have he := edge_le h₁ h₂ hcover h₀ hd hp ha hinner hedge (.inr hlaw)
  have hs := signSpaceEdgeAt_of_shifted_upper_bound hMe hC hlow hupper
  have hv := Arithmetic.legendreHasseBound_proved
  refine paleyCliqueConst_lt_of_forcing_threshold (b := b) (lam := lam) (gam := gam)
    (eta := eta) (z := z) (by norm_num [lam]) (by norm_num [gam]) (by norm_num [eta])
    (by norm_num) (sub_pos.mp (lt_trans (by norm_num) semi_forcing_margin))
    (forcingNormBound_of_bounds hm hv) (mixedFormVanishes_of_bounds (by norm_num) hm hv) ?_
  exact fun t ht => hs t (he.trans_lt ht)

end Transfer

end Degree8

/-! ## The normalized clique-frame state -/

namespace Frame

abbrev Mat (n : ℕ) := Matrix (Fin n) (Fin n) ℝ

variable {m n : ℕ}

/-- Normalized trace on the target of the positive map. -/
@[expose] def τ (A : Mat n) : ℝ := A.trace / n

/-- Evaluation of a word against the normalized frame. -/
@[expose] def ρ (F : Mat n) (Φ : Mat m →ₗ[ℝ] Mat n) : Mat m →ₗ[ℝ] ℝ where
  toFun Y := τ (F * Φ Y)
  map_add' X Y := by simp [τ, Matrix.mul_add, add_div]
  map_smul' r X := by simp [τ, mul_div_assoc]

variable {F : Mat n} {Φ : Mat m →ₗ[ℝ] Mat n}

open scoped MatrixOrder in
private lemma trace_positive {A : Mat n} (hF : F.PosSemidef) (hA : A.PosSemidef) :
    0 ≤ τ (F * A) := by
  obtain ⟨B, rfl⟩ := CStarAlgebra.nonneg_iff_eq_star_mul_self.mp hF.nonneg
  unfold τ
  rw [Matrix.star_eq_conjTranspose, Matrix.trace_mul_cycle, Matrix.trace_mul_cycle]
  exact div_nonneg (hA.mul_mul_conjTranspose_same B).trace_nonneg (by positivity)

private lemma state_transpose (hF : F.PosSemidef) (Y : Mat m) (ht : Φ Yᵀ = (Φ Y)ᵀ) :
    ρ F Φ Yᵀ = ρ F Φ Y := by
  change (F * Φ Yᵀ).trace / n = (F * Φ Y).trace / n
  rw [ht, ← Matrix.trace_transpose, Matrix.transpose_mul, Matrix.transpose_transpose,
    (Matrix.isHermitian_iff_isSymm.mp hF.isHermitian).eq, Matrix.trace_mul_comm]

private lemma state_sq (r : Mat m →ₗ[ℝ] ℝ) (h1 : r 1 = 1)
    (hpos : ∀ A, A.PosSemidef → 0 ≤ r A) (Y : Mat m) (ht : r Yᵀ = r Y) :
    |r Y| ^ 2 ≤ r (Yᵀ * Y) := by
  let W := Y - r Y • (1 : Mat m)
  have hw : (Wᵀ * W).PosSemidef := by
    simpa using Matrix.posSemidef_conjTranspose_mul_self W
  have h := hpos _ hw
  simp only [W, transpose_sub, transpose_smul, transpose_one, Matrix.sub_mul, Matrix.mul_sub,
    smul_mul_assoc, mul_smul_comm, Matrix.one_mul, Matrix.mul_one, map_sub, map_smul,
    smul_eq_mul, h1, ht] at h
  rw [sq_abs]
  linarith only [h]

/-- Scalar Jensen in the spectral decomposition of a single positive matrix.
No trace identity for the state is used. -/
theorem state_jensen (r : Mat m →ₗ[ℝ] ℝ) (h1 : r 1 = 1)
    (hpos : ∀ A, A.PosSemidef → 0 ≤ r A) {B : Mat m} (hB : B.PosSemidef) (k : ℕ) :
    (r B) ^ k ≤ r (B ^ k) := by
  let U := hB.isHermitian.eigenvectorUnitary
  let T := Unitary.conjStarAlgAut ℝ _ U
  let d := hB.isHermitian.eigenvalues
  let P (i : Fin m) : Mat m := diagonal (fun j => if i = j then 1 else 0)
  let w := fun i => r (T (P i))
  have hw (i : Fin m) : 0 ≤ w i := by
    apply hpos
    have hp : (P i).PosSemidef :=
      posSemidef_diagonal_iff.mpr fun j => by split <;> norm_num
    exact hp.mul_mul_conjTranspose_same U.val
  have hdiag (v : Fin m → ℝ) : diagonal v = ∑ i, v i • P i := by
    ext a b
    by_cases h : a = b
    · subst b
      simp [Matrix.sum_apply, P]
    · simp [Matrix.sum_apply, P, diagonal_apply_ne _ h]
  have hspec : B = T (diagonal d) := by
    simpa only [RCLike.ofReal_real_eq_id, Function.id_comp] using hB.isHermitian.spectral_theorem
  have hm (j : ℕ) : r (B ^ j) = ∑ i, w i * (d i) ^ j := by
    rw [hspec, ← map_pow, diagonal_pow, hdiag, map_sum, map_sum]
    simp only [map_smul, smul_eq_mul, Pi.pow_apply, w, mul_comm]
  have hw1 : ∑ i, w i = 1 := by simpa [h1] using (hm 0).symm
  have hr : r B = ∑ i, w i * d i := by simpa using hm 1
  rw [hr, hm]
  simpa only [smul_eq_mul] using
    (convexOn_pow (𝕜 := ℝ) k).map_sum_le (fun i _ => hw i) hw1
      (p := d) (fun i _ => hB.eigenvalues_nonneg i)

private lemma trace_sq_bound {A : Mat m} (hF : F.PosSemidef) (hA : A.PosSemidef)
    (hpos : ∀ B, B.PosSemidef → (Φ B).PosSemidef)
    (hks : ∀ B, B.IsHermitian → (Φ (B ^ 2) - (Φ B) ^ 2).PosSemidef) :
    ρ F Φ A ≤ √(τ (F ^ 2) * τ (Φ (A ^ 2))) := by
  have ht := Spectral.trace_mul_sq_le (isHermitian_iff_isSymm.mp hF.isHermitian)
    (isHermitian_iff_isSymm.mp (hpos A hA).isHermitian)
  have hle := (hks A hA.isHermitian).trace_nonneg
  rw [trace_sub, sub_nonneg] at hle
  have h : (ρ F Φ A) ^ 2 ≤ τ (F ^ 2) * τ (Φ (A ^ 2)) := by
    change ((F * Φ A).trace / n) ^ 2 ≤ _
    unfold τ
    rw [div_pow, div_mul_div_comm, ← sq]
    apply div_le_div_of_nonneg_right _ (by positivity)
    rw [sq (Φ A)] at hle
    rw [sq F]
    exact ht.trans (mul_le_mul_of_nonneg_left hle (by
      simpa [sq] using (hF.pow 2).trace_nonneg))
  exact le_sqrt_of_sq_le h

/-- The real state is invariant under transpose. For the first inequality it
suffices for the positive map to preserve transpose at the single input Y. -/
theorem state_moment_chain (hF : F.PosSemidef) (hτ : τ F = 1) (h1 : Φ 1 = 1)
    (hpos : ∀ A, A.PosSemidef → (Φ A).PosSemidef)
    (hks : ∀ A, A.IsHermitian → (Φ (A ^ 2) - (Φ A) ^ 2).PosSemidef)
    (Y : Mat m) (ht : Φ Yᵀ = (Φ Y)ᵀ) (k : ℕ) :
    let B := Yᵀ * Y
    |ρ F Φ Y| ^ (2 * k) ≤ (ρ F Φ B) ^ k ∧
    (ρ F Φ B) ^ k ≤ ρ F Φ (B ^ k) ∧
    ρ F Φ (B ^ k) ≤ √(τ (F ^ 2) * τ (Φ (B ^ (2 * k)))) := by
  let B := Yᵀ * Y
  have hB : B.PosSemidef := by simpa [B] using posSemidef_conjTranspose_mul_self Y
  have hu : ρ F Φ 1 = 1 := by change τ (F * Φ 1) = 1; rw [h1, Matrix.mul_one, hτ]
  have hp (A) (h : A.PosSemidef) : 0 ≤ ρ F Φ A := trace_positive hF (hpos A h)
  have hs := state_sq _ hu hp Y (state_transpose hF Y ht)
  refine ⟨?_, state_jensen _ hu hp hB k, ?_⟩
  · rw [pow_mul]
    exact pow_le_pow_left₀ (sq_nonneg _) hs k
  · rw [Nat.mul_comm, pow_mul]
    exact trace_sq_bound hF (hB.pow k) hpos hks

/-- Squaring the state bound explains why the input power is 4k for a norm
of Y, or 2k for a norm of B. -/
theorem state_power (hF : F.PosSemidef) (hτ : τ F = 1) (h1 : Φ 1 = 1)
    (hpos : ∀ A, A.PosSemidef → (Φ A).PosSemidef)
    (hks : ∀ A, A.IsHermitian → (Φ (A ^ 2) - (Φ A) ^ 2).PosSemidef)
    (Y : Mat m) (ht : Φ Yᵀ = (Φ Y)ᵀ) (k : ℕ) :
    |ρ F Φ Y| ^ (4 * k) ≤ τ (F ^ 2) * τ (Φ ((Yᵀ * Y) ^ (2 * k))) := by
  obtain ⟨ha, hb, hc⟩ := state_moment_chain hF hτ h1 hpos hks Y ht k
  have hB : (Yᵀ * Y).PosSemidef := by simpa using posSemidef_conjTranspose_mul_self Y
  have hf : 0 ≤ τ (F ^ 2) := div_nonneg (hF.pow 2).trace_nonneg (by positivity)
  have hp := (hpos _ (hB.pow (2 * k))).trace_nonneg
  rw [show 4 * k = 2 * k * 2 by omega, pow_mul]
  exact (pow_le_pow_left₀ (by positivity) (ha.trans (hb.trans hc)) 2).trans_eq
    (Real.sq_sqrt (mul_nonneg hf (div_nonneg hp (by positivity))))

/-! ## Taking roots along the logarithmic sequence -/

/-- The exponent used in Section 12 is rounded down. -/
@[expose] def momentOrder (K : ℝ) (p : ℕ) := ⌊K * log (log p)⌋₊

private lemma log_top : Tendsto (fun p : ℕ => log p) atTop atTop :=
  tendsto_log_atTop.comp tendsto_natCast_atTop_atTop

private lemma twice_log_top : Tendsto (fun p : ℕ => log (log p)) atTop atTop :=
  tendsto_log_atTop.comp log_top

private lemma order_top {K : ℝ} (hK : 0 < K) : Tendsto (momentOrder K) atTop atTop :=
  tendsto_nat_floor_atTop.comp (twice_log_top.const_mul_atTop hK)

/-- The square-root saving absorbs any fixed exponential in the moment order. -/
private lemma slow_power {K D : ℝ} (hK : 0 < K) (hD : 1 < D) :
    ∀ᶠ p : ℕ in atTop, D ^ momentOrder K p ≤ √p := by
  have hl := log_pos hD
  have hd : 0 < D := by linarith
  have hd' : 0 < 2 * K * log D := by positivity
  have hsmall := isLittleO_log_id_atTop.bound (one_div_pos.mpr hd')
  filter_upwards [log_top.eventually hsmall, log_top.eventually (eventually_gt_atTop 1),
    eventually_gt_atTop 0] with p hs hp hp'
  have hu := log_pos hp
  have hu' : 0 < log p := by linarith
  have hp₀ : (0 : ℝ) < p := by exact_mod_cast hp'
  change ‖log (log p)‖ ≤ 1 / (2 * K * log D) * ‖log p‖ at hs
  rw [Real.norm_eq_abs, abs_of_pos hu, Real.norm_eq_abs, abs_of_pos hu',
    div_mul_eq_mul_div, one_mul, le_div_iff₀ hd'] at hs
  apply (log_le_log_iff (by positivity) (by positivity)).mp
  rw [log_pow, log_sqrt hp₀.le]
  have hk : (momentOrder K p : ℝ) ≤ K * log (log p) := Nat.floor_le (by positivity)
  linarith only [hs, mul_le_mul_of_nonneg_right hk hl.le]

private lemma error_le {K q : ℝ} (hK : 0 < K) (hq : 0 < q) (C : ℝ) :
    ∀ᶠ p : ℕ in atTop, C ^ (2 * momentOrder K p) / √p ≤ q ^ (4 * momentOrder K p) := by
  let D := C ^ 2 / q ^ 4
  have hd : 0 ≤ D := by unfold D; positivity
  filter_upwards [slow_power hK (D := D + 2) (by linarith),
    eventually_gt_atTop 0] with p h hp
  have hb := (pow_le_pow_left₀ hd (show D ≤ D + 2 by linarith) (momentOrder K p)).trans h
  unfold D at hb
  rw [div_pow, div_le_iff₀ (by positivity), mul_comm] at hb
  rw [pow_mul, pow_mul, div_le_iff₀ (by positivity)]
  exact hb

/-- Every base strictly larger than the limiting factor absorbs the frame cost. -/
private lemma frame_cost {K a L : ℝ} (hK : 0 < K) (ha : exp (1 / (4 * K)) < a)
    (hL : 0 < L) :
    ∀ᶠ p : ℕ in atTop, L * log p ≤ a ^ (4 * momentOrder K p) := by
  have ha₀ := (exp_pos _).trans ha
  have hlog := (log_lt_log (exp_pos _) ha)
  rw [log_exp] at hlog
  have hl : 0 < log a := lt_trans (by positivity) hlog
  have hd : 0 < 4 * K * log a - 1 := by
    rw [sub_pos, mul_comm (4 * K)]
    exact (div_lt_iff₀ (by positivity)).mp hlog
  filter_upwards [log_top.eventually (eventually_gt_atTop 0),
    twice_log_top.eventually (eventually_ge_atTop ((log L + 4 * log a) /
      (4 * K * log a - 1)))] with p hp h
  rw [div_le_iff₀ hd] at h
  apply (log_le_log_iff (mul_pos hL hp) (by positivity)).mp
  rw [log_mul hL.ne' hp.ne', log_pow]
  push_cast
  have hk : K * log (log p) < (momentOrder K p : ℝ) + 1 := Nat.lt_floor_add_one _
  linarith only [h, mul_lt_mul_of_pos_right hk hl]

variable {l : Filter ℕ} {R K C_F C_B ε : ℝ} {r : ℕ → ℝ}

/-- A scalar form of the root estimate. The comparison radius q is positive
even when R vanishes, so the error estimate never divides by R. -/
theorem eventually_root_le (hl : l ≤ atTop) (hK : 0 < K) (hR : 0 ≤ R)
    (h : ∀ᶠ p in l, let k := momentOrder K p
      |r p| ^ (4 * k) ≤ C_F * log p * (R ^ (4 * k) + C_B ^ (2 * k) / √p))
    (hε : 0 < ε) :
    ∀ᶠ p in l, |r p| ≤ exp (1 / (4 * K)) * R + ε := by
  let E := exp (1 / (4 * K))
  let T := E * R + ε
  have he : 0 < E := exp_pos _
  have ht : 0 < T := by unfold T; positivity
  obtain ⟨q, hqR, hqT⟩ := exists_between (show R < T / E by
    rw [lt_div_iff₀ he]; unfold T; linarith)
  have hq := hR.trans_lt hqR
  have ha : E < T / q := by
    rw [lt_div_iff₀ hq, mul_comm]
    exact (lt_div_iff₀ he).mp hqT
  let L := max C_F 1
  have hL : 0 < L := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  filter_upwards [h, (error_le hK hq C_B).filter_mono hl,
    (frame_cost hK ha (show 0 < 2 * L by positivity)).filter_mono hl,
    (log_top.eventually (eventually_gt_atTop 0)).filter_mono hl,
    ((order_top hK).eventually (eventually_gt_atTop 0)).filter_mono hl] with p hp herr hc hu hk
  let k := momentOrder K p
  have hk' : 0 < k := hk
  have hB : 0 ≤ C_B ^ (2 * k) := by rw [pow_mul]; positivity
  apply (pow_le_pow_iff_left₀ (abs_nonneg _) ht.le (show 4 * k ≠ 0 by positivity)).mp
  refine hp.trans ?_
  calc
    _ ≤ L * log p * (q ^ (4 * k) + q ^ (4 * k)) := by
      apply mul_le_mul (mul_le_mul_of_nonneg_right (le_max_left _ _) hu.le)
        (add_le_add (pow_le_pow_left₀ hR hqR.le _) herr) _ (mul_nonneg hL.le hu.le)
      exact add_nonneg (by positivity) (div_nonneg hB (sqrt_nonneg _))
    _ = 2 * L * log p * q ^ (4 * k) := by ring
    _ ≤ T ^ (4 * k) := by
      rw [div_pow, le_div_iff₀ (by positivity)] at hc
      exact hc

/-- Sending K to infinity removes the logarithmic loss. -/
theorem root_limsup_le [l.NeBot] (hl : l ≤ atTop) (hR : 0 ≤ R)
    (h : ∀ K : ℝ, 0 < K → ∀ᶠ p in l, let k := momentOrder K p
      |r p| ^ (4 * k) ≤ C_F * log p * (R ^ (4 * k) + C_B ^ (2 * k) / √p)) :
    limsup (fun p => |r p|) l ≤ R := by
  have ht : Tendsto (fun K : ℝ => 1 / (4 * K)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_id.const_mul_atTop (by norm_num : (0 : ℝ) < 4))
  have he : Tendsto (fun K : ℝ => exp (1 / (4 * K)) * R) atTop (𝓝 R) := by
    simpa using ht.rexp.mul_const R
  apply ge_of_tendsto he
  filter_upwards [eventually_gt_atTop 0] with K hK
  apply le_of_forall_pos_le_add
  intro ε hε
  exact limsup_le_of_le (isCoboundedUnder_le_of_le l fun i => abs_nonneg (r i))
    (eventually_root_le hl hK hR (h K hK) hε)

section Sequence

variable {d n : ℕ → ℕ} {W : ∀ p, Mat (n p)} {Y : ∀ p, Mat (d p)}
    {Ψ : ∀ p, Mat (d p) →ₗ[ℝ] Mat (n p)}
    (hframe : ∀ᶠ p in l, (W p).PosSemidef ∧ τ (W p) = 1 ∧
      τ (W p ^ 2) ≤ C_F * log p)
    (hmap : ∀ᶠ p in l, Ψ p 1 = 1 ∧ Ψ p (Y p)ᵀ = (Ψ p (Y p))ᵀ ∧
      (∀ A, A.PosSemidef → (Ψ p A).PosSemidef) ∧
      (∀ A, A.IsHermitian → (Ψ p (A ^ 2) - (Ψ p A) ^ 2).PosSemidef))

include hframe hmap

private lemma frame_power_bound
    (htrace : ∀ᶠ p in l, let k := momentOrder K p
      τ (Ψ p (((Y p)ᵀ * Y p) ^ (2 * k))) ≤ R ^ (4 * k) + C_B ^ (2 * k) / √p) :
    ∀ᶠ p in l, let k := momentOrder K p
      |ρ (W p) (Ψ p) (Y p)| ^ (4 * k) ≤
        C_F * log p * (R ^ (4 * k) + C_B ^ (2 * k) / √p) := by
  filter_upwards [hframe, hmap, htrace] with p hf hm ht
  obtain ⟨hW, hτ, hw⟩ := hf
  obtain ⟨h1, hstar, hp, hs⟩ := hm
  have hB : ((Y p)ᵀ * Y p).PosSemidef := by
    simpa using posSemidef_conjTranspose_mul_self (Y p)
  have hnn : 0 ≤ τ (W p ^ 2) := div_nonneg (hW.pow 2).trace_nonneg (by positivity)
  refine (state_power hW hτ h1 hp hs _ hstar (momentOrder K p)).trans
    (mul_le_mul hw ht ?_ (hnn.trans hw))
  exact div_nonneg (hp _ (hB.pow _)).trace_nonneg (by positivity)

/-- The fixed-K estimate, for any filter going to infinity, including the prime filter. -/
theorem state_norm_eventually_le (hl : l ≤ atTop) (hK : 0 < K) (hR : 0 ≤ R)
    (htrace : ∀ᶠ p in l, let k := momentOrder K p
      τ (Ψ p (((Y p)ᵀ * Y p) ^ (2 * k))) ≤ R ^ (4 * k) + C_B ^ (2 * k) / √p)
    (hε : 0 < ε) :
    ∀ᶠ p in l, |ρ (W p) (Ψ p) (Y p)| ≤ exp (1 / (4 * K)) * R + ε :=
  eventually_root_le hl hK hR (frame_power_bound hframe hmap htrace) hε

/-- Section 12 with R the reduced norm of Y. The estimate includes R = 0. -/
theorem state_norm_limsup_le [l.NeBot] (hl : l ≤ atTop) (hR : 0 ≤ R)
    (htrace : ∀ K : ℝ, 0 < K → ∀ᶠ p in l, let k := momentOrder K p
      τ (Ψ p (((Y p)ᵀ * Y p) ^ (2 * k))) ≤ R ^ (4 * k) + C_B ^ (2 * k) / √p) :
    limsup (fun p => |ρ (W p) (Ψ p) (Y p)|) l ≤ R :=
  root_limsup_le hl hR (fun K hK => frame_power_bound hframe hmap (htrace K hK))

/-- If R instead bounds the norm of B = YᵀY, taking roots gives the factor √R. -/
theorem state_norm_eventually_le_of_gram (hl : l ≤ atTop) (hK : 0 < K) (hR : 0 ≤ R)
    (htrace : ∀ᶠ p in l, let k := momentOrder K p
      τ (Ψ p (((Y p)ᵀ * Y p) ^ (2 * k))) ≤ R ^ (2 * k) + C_B ^ (2 * k) / √p)
    (hε : 0 < ε) :
    ∀ᶠ p in l, |ρ (W p) (Ψ p) (Y p)| ≤ exp (1 / (4 * K)) * √R + ε := by
  refine state_norm_eventually_le hframe hmap hl hK (sqrt_nonneg R) (C_B := C_B) ?_ hε
  filter_upwards [htrace] with p hp
  dsimp only
  rw [show 4 * momentOrder K p = 2 * (2 * momentOrder K p) by omega,
    pow_mul (√R), Real.sq_sqrt hR]
  exact hp

theorem state_norm_limsup_le_of_gram [l.NeBot] (hl : l ≤ atTop) (hR : 0 ≤ R)
    (htrace : ∀ K : ℝ, 0 < K → ∀ᶠ p in l, let k := momentOrder K p
      τ (Ψ p (((Y p)ᵀ * Y p) ^ (2 * k))) ≤ R ^ (2 * k) + C_B ^ (2 * k) / √p) :
    limsup (fun p => |ρ (W p) (Ψ p) (Y p)|) l ≤ √R := by
  refine state_norm_limsup_le hframe hmap hl (sqrt_nonneg R) (C_B := C_B) ?_
  intro K hK
  filter_upwards [htrace K hK] with p hp
  dsimp only
  rw [show 4 * momentOrder K p = 2 * (2 * momentOrder K p) by omega,
    pow_mul (√R), Real.sq_sqrt hR]
  exact hp

end Sequence

end Frame

end Paley.Tree

end
