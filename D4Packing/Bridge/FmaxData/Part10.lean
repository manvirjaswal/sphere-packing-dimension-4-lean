/-
Copyright (c) 2026 Manvir Jaswal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Manvir Jaswal
-/
import D4Packing.Bridge.FmaxData.Part9

namespace D4Packing.Bridge

noncomputable section

theorem fmaxQ_leaf54 (t : ℝ) (h1 : (127639 / 512000 : ℝ) ≤ t) (h2 : t ≤ (65321 / 256000 : ℝ)) : 0 ≤ fmaxQ t := by
  have ha : 0 ≤ t - (127639 / 512000 : ℝ) := by linarith
  have hb : 0 ≤ (65321 / 256000 : ℝ) - t := by linarith
  have e : fmaxQ t * (19860857243854539712080765166683 / 2417851639229258349412352000000000000000000000000000 : ℝ) = (70319579747956116890106595867725387129830104738545593354521 / 4722366482869645213696000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 0 * ((65321 / 256000 : ℝ) - t) ^ 9 + (432026395668037676063028305469521647955452362493178618354271 / 2361183241434822606848000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 1 * ((65321 / 256000 : ℝ) - t) ^ 8 + (285821903066312989913240670107865510305001359072884326435169 / 295147905179352825856000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 2 * ((65321 / 256000 : ℝ) - t) ^ 7 + (429032849886585890962914452416532864783619932609119368332979 / 147573952589676412928000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 3 * ((65321 / 256000 : ℝ) - t) ^ 6 + (808274611639964535160721698674066718002392407754308630152743 / 147573952589676412928000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 4 * ((65321 / 256000 : ℝ) - t) ^ 5 + (497265707317469752063991963039402855028459867587885040250777 / 73786976294838206464000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 5 * ((65321 / 256000 : ℝ) - t) ^ 4 + (100207090434971469255117860574393676977900654447596835439501 / 18446744073709551616000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 6 * ((65321 / 256000 : ℝ) - t) ^ 3 + (25576772982506325737775080475012776063268073700003733361631 / 9223372036854775808000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 7 * ((65321 / 256000 : ℝ) - t) ^ 2 + (15036927494767137277238267063755533068939203568154617098209 / 18446744073709551616000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 8 * ((65321 / 256000 : ℝ) - t) ^ 1 + (971306969204658536905648201470962549504559829380776108839 / 9223372036854775808000000000000000000000000000000000000000000 : ℝ) * (t - (127639 / 512000 : ℝ)) ^ 9 * ((65321 / 256000 : ℝ) - t) ^ 0 := by
    unfold fmaxQ; ring
  have hpos : 0 ≤ fmaxQ t * (19860857243854539712080765166683 / 2417851639229258349412352000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0)) (pow_nonneg hb 9)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb 8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 7))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb 6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 5))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb 4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 3))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb 2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 1))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem fmaxQ_leaf55 (t : ℝ) (h1 : (65321 / 256000 : ℝ) ≤ t) (h2 : t ≤ (17081 / 64000 : ℝ)) : 0 ≤ fmaxQ t := by
  have ha : 0 ≤ t - (65321 / 256000 : ℝ) := by linarith
  have hb : 0 ≤ (17081 / 64000 : ℝ) - t := by linarith
  have e : fmaxQ t * (19860857243854539712080765166683 / 4722366482869645213696000000000000000000000000000 : ℝ) = (971306969204658536905648201470962549504559829380776108839 / 9223372036854775808000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 0 * ((17081 / 64000 : ℝ) - t) ^ 9 + (2797090168439660804803558593990113941920977956281584460111 / 2305843009213693952000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 1 * ((17081 / 64000 : ℝ) - t) ^ 8 + (876942032467552722731436400726721509968887404432430974271 / 144115188075855872000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 2 * ((17081 / 64000 : ℝ) - t) ^ 7 + (629840024474579893713289603411121915260070183088136588739 / 36028797018963968000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 3 * ((17081 / 64000 : ℝ) - t) ^ 6 + (572237956458221562484852632121870022433980772972734891737 / 18014398509481984000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 4 * ((17081 / 64000 : ℝ) - t) ^ 5 + (170846153814476613115545586110214358291652842277186948457 / 4503599627370496000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 5 * ((17081 / 64000 : ℝ) - t) ^ 4 + (16790926320823758796610058363412542525080799432295269459 / 562949953421312000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 6 * ((17081 / 64000 : ℝ) - t) ^ 3 + (2098476549705301459805318424735330159560876471254809071 / 140737488355328000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 7 * ((17081 / 64000 : ℝ) - t) ^ 2 + (606015030388216034791505729265169702878669747143460831 / 140737488355328000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 8 * ((17081 / 64000 : ℝ) - t) ^ 1 + (19278257419013281122512109096207200356648402770379799 / 35184372088832000000000000000000000000000000000000000000 : ℝ) * (t - (65321 / 256000 : ℝ)) ^ 9 * ((17081 / 64000 : ℝ) - t) ^ 0 := by
    unfold fmaxQ; ring
  have hpos : 0 ≤ fmaxQ t * (19860857243854539712080765166683 / 4722366482869645213696000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0)) (pow_nonneg hb 9)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb 8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 7))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb 6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 5))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb 4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 3))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb 2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 1))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem fmaxQ_leaf56 (t : ℝ) (h1 : (17081 / 64000 : ℝ) ≤ t) (h2 : t ≤ (5021 / 16000 : ℝ)) : 0 ≤ fmaxQ t := by
  have ha : 0 ≤ t - (17081 / 64000 : ℝ) := by linarith
  have hb : 0 ≤ (5021 / 16000 : ℝ) - t := by linarith
  have e : fmaxQ t * (19860857243854539712080765166683 / 18014398509481984000000000000000000000000000 : ℝ) = (19278257419013281122512109096207200356648402770379799 / 35184372088832000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 0 * ((5021 / 16000 : ℝ) - t) ^ 9 + (65376638366845403930384795016038578292627094380907531 / 8796093022208000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 1 * ((5021 / 16000 : ℝ) - t) ^ 8 + (23495885318820585278467854920640825688754351447228471 / 549755813888000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 2 * ((5021 / 16000 : ℝ) - t) ^ 7 + (18883567591153893041513597788487749874761384121318359 / 137438953472000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 3 * ((5021 / 16000 : ℝ) - t) ^ 6 + (18827075275427502121760443408683704271140293900828057 / 68719476736000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 4 * ((5021 / 16000 : ℝ) - t) ^ 5 + (6073337727808985520667104637135016551429111201546237 / 17179869184000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 5 * ((5021 / 16000 : ℝ) - t) ^ 4 + (636974017405931694352128995366338171996505731052539 / 2147483648000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 6 * ((5021 / 16000 : ℝ) - t) ^ 3 + (84097293253525346073217550051056862216927771747171 / 536870912000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 7 * ((5021 / 16000 : ℝ) - t) ^ 2 + (25440593564042931415572687014387383010494108521711 / 536870912000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 8 * ((5021 / 16000 : ℝ) - t) ^ 1 + (841670095086821423824457932148469632925037419539 / 134217728000000000000000000000000000000000000000000 : ℝ) * (t - (17081 / 64000 : ℝ)) ^ 9 * ((5021 / 16000 : ℝ) - t) ^ 0 := by
    unfold fmaxQ; ring
  have hpos : 0 ≤ fmaxQ t * (19860857243854539712080765166683 / 18014398509481984000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0)) (pow_nonneg hb 9)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb 8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 7))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb 6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 5))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb 4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 3))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb 2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 1))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem fmaxQ_leaf57 (t : ℝ) (h1 : (5021 / 16000 : ℝ) ≤ t) (h2 : t ≤ (1003 / 2000 : ℝ)) : 0 ≤ fmaxQ t := by
  have ha : 0 ≤ t - (5021 / 16000 : ℝ) := by linarith
  have hb : 0 ≤ (1003 / 2000 : ℝ) - t := by linarith
  have e : fmaxQ t * (19860857243854539712080765166683 / 68719476736000000000000000000000000000 : ℝ) = (841670095086821423824457932148469632925037419539 / 134217728000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 0 * ((1003 / 2000 : ℝ) - t) ^ 9 + (1554320089358004082065989991536718808891571919693 / 16777216000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 1 * ((1003 / 2000 : ℝ) - t) ^ 8 + (297923890744232066843651791259198430001876655099 / 524288000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 2 * ((1003 / 2000 : ℝ) - t) ^ 7 + (124436274146188785204037306235532744507266631033 / 65536000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 3 * ((1003 / 2000 : ℝ) - t) ^ 6 + (62435820202155968017924559754536821071019590157 / 16384000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 4 * ((1003 / 2000 : ℝ) - t) ^ 5 + (9704180617492259865161617849474503872201803451 / 2048000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 5 * ((1003 / 2000 : ℝ) - t) ^ 4 + (458941431140142973723847966460413705591888831 / 128000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 6 * ((1003 / 2000 : ℝ) - t) ^ 3 + (24263331774708357403271841641359871199835357 / 16000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 7 * ((1003 / 2000 : ℝ) - t) ^ 2 + (2203573231908779003890557661246080622467051 / 8000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 8 * ((1003 / 2000 : ℝ) - t) ^ 1 + (10009704237458814256813072373477 / 1000000000000000000000000000000000000000000 : ℝ) * (t - (5021 / 16000 : ℝ)) ^ 9 * ((1003 / 2000 : ℝ) - t) ^ 0 := by
    unfold fmaxQ; ring
  have hpos : 0 ≤ fmaxQ t * (19860857243854539712080765166683 / 68719476736000000000000000000000000000 : ℝ) := by
    rw [e]
    exact add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 0)) (pow_nonneg hb 9)) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 1)) (pow_nonneg hb 8))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 2)) (pow_nonneg hb 7))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 3)) (pow_nonneg hb 6))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 4)) (pow_nonneg hb 5))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 5)) (pow_nonneg hb 4))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 6)) (pow_nonneg hb 3))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 7)) (pow_nonneg hb 2))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 8)) (pow_nonneg hb 1))) (mul_nonneg (mul_nonneg (by norm_num) (pow_nonneg ha 9)) (pow_nonneg hb 0))
  exact nonneg_of_mul_nonneg_left hpos (by norm_num)

theorem fmaxQ_nonneg (t : ℝ) (h1 : (-1 : ℝ) ≤ t) (h2 : t ≤ (1003 / 2000 : ℝ)) : 0 ≤ fmaxQ t := by
  by_cases c0 : t ≤ (-124997 / 128000 : ℝ)
  · exact fmaxQ_leaf0 t h1 c0
  by_cases c1 : t ≤ (-246991 / 256000 : ℝ)
  · exact fmaxQ_leaf1 t (not_le.mp c0).le c1
  by_cases c2 : t ≤ (-490979 / 512000 : ℝ)
  · exact fmaxQ_leaf2 t (not_le.mp c1).le c2
  by_cases c3 : t ≤ (-195791 / 204800 : ℝ)
  · exact fmaxQ_leaf3 t (not_le.mp c2).le c3
  by_cases c4 : t ≤ (-1954907 / 2048000 : ℝ)
  · exact fmaxQ_leaf4 t (not_le.mp c3).le c4
  by_cases c5 : t ≤ (-3906811 / 4096000 : ℝ)
  · exact fmaxQ_leaf5 t (not_le.mp c4).le c5
  by_cases c6 : t ≤ (-6250297 / 6553600 : ℝ)
  · exact fmaxQ_leaf6 t (not_le.mp c5).le c6
  by_cases c7 : t ≤ (-62499967 / 65536000 : ℝ)
  · exact fmaxQ_leaf7 t (not_le.mp c6).le c7
  by_cases c8 : t ≤ (-15624241 / 16384000 : ℝ)
  · exact fmaxQ_leaf8 t (not_le.mp c7).le c8
  by_cases c9 : t ≤ (-7810619 / 8192000 : ℝ)
  · exact fmaxQ_leaf9 t (not_le.mp c8).le c9
  by_cases c10 : t ≤ (-60997 / 64000 : ℝ)
  · exact fmaxQ_leaf10 t (not_le.mp c9).le c10
  by_cases c11 : t ≤ (-28997 / 32000 : ℝ)
  · exact fmaxQ_leaf11 t (not_le.mp c10).le c11
  by_cases c12 : t ≤ (-12997 / 16000 : ℝ)
  · exact fmaxQ_leaf12 t (not_le.mp c11).le c12
  by_cases c13 : t ≤ (-9797 / 12800 : ℝ)
  · exact fmaxQ_leaf13 t (not_le.mp c12).le c13
  by_cases c14 : t ≤ (-192937 / 256000 : ℝ)
  · exact fmaxQ_leaf14 t (not_le.mp c13).le c14
  by_cases c15 : t ≤ (-3083989 / 4096000 : ℝ)
  · exact fmaxQ_leaf15 t (not_le.mp c14).le c15
  by_cases c16 : t ≤ (-246599 / 327680 : ℝ)
  · exact fmaxQ_leaf16 t (not_le.mp c15).le c16
  by_cases c17 : t ≤ (-12326947 / 16384000 : ℝ)
  · exact fmaxQ_leaf17 t (not_le.mp c16).le c17
  by_cases c18 : t ≤ (-9860957 / 13107200 : ℝ)
  · exact fmaxQ_leaf18 t (not_le.mp c17).le c18
  by_cases c19 : t ≤ (-24650891 / 32768000 : ℝ)
  · exact fmaxQ_leaf19 t (not_le.mp c18).le c19
  by_cases c20 : t ≤ (-1540493 / 2048000 : ℝ)
  · exact fmaxQ_leaf20 t (not_le.mp c19).le c20
  by_cases c21 : t ≤ (-153749 / 204800 : ℝ)
  · exact fmaxQ_leaf21 t (not_le.mp c20).le c21
  by_cases c22 : t ≤ (-382871 / 512000 : ℝ)
  · exact fmaxQ_leaf22 t (not_le.mp c21).le c22
  by_cases c23 : t ≤ (-94967 / 128000 : ℝ)
  · exact fmaxQ_leaf23 t (not_le.mp c22).le c23
  by_cases c24 : t ≤ (-22991 / 32000 : ℝ)
  · exact fmaxQ_leaf24 t (not_le.mp c23).le c24
  by_cases c25 : t ≤ (-4997 / 8000 : ℝ)
  · exact fmaxQ_leaf25 t (not_le.mp c24).le c25
  by_cases c26 : t ≤ (-6991 / 16000 : ℝ)
  · exact fmaxQ_leaf26 t (not_le.mp c25).le c26
  by_cases c27 : t ≤ (-10979 / 32000 : ℝ)
  · exact fmaxQ_leaf27 t (not_le.mp c26).le c27
  by_cases c28 : t ≤ (-40913 / 128000 : ℝ)
  · exact fmaxQ_leaf28 t (not_le.mp c27).le c28
  by_cases c29 : t ≤ (-78823 / 256000 : ℝ)
  · exact fmaxQ_leaf29 t (not_le.mp c28).le c29
  by_cases c30 : t ≤ (-154643 / 512000 : ℝ)
  · exact fmaxQ_leaf30 t (not_le.mp c29).le c30
  by_cases c31 : t ≤ (-306283 / 1024000 : ℝ)
  · exact fmaxQ_leaf31 t (not_le.mp c30).le c31
  by_cases c32 : t ≤ (-1222129 / 4096000 : ℝ)
  · exact fmaxQ_leaf32 t (not_le.mp c31).le c32
  by_cases c33 : t ≤ (-488251 / 1638400 : ℝ)
  · exact fmaxQ_leaf33 t (not_le.mp c32).le c33
  by_cases c34 : t ≤ (-4879507 / 16384000 : ℝ)
  · exact fmaxQ_leaf34 t (not_le.mp c33).le c34
  by_cases c35 : t ≤ (-9756011 / 32768000 : ℝ)
  · exact fmaxQ_leaf35 t (not_le.mp c34).le c35
  by_cases c36 : t ≤ (-19509019 / 65536000 : ℝ)
  · exact fmaxQ_leaf36 t (not_le.mp c35).le c36
  by_cases c37 : t ≤ (-7803007 / 26214400 : ℝ)
  · exact fmaxQ_leaf37 t (not_le.mp c36).le c37
  by_cases c38 : t ≤ (-609563 / 2048000 : ℝ)
  · exact fmaxQ_leaf38 t (not_le.mp c37).le c38
  by_cases c39 : t ≤ (-3791 / 12800 : ℝ)
  · exact fmaxQ_leaf39 t (not_le.mp c38).le c39
  by_cases c40 : t ≤ (-997 / 4000 : ℝ)
  · exact fmaxQ_leaf40 t (not_le.mp c39).le c40
  by_cases c41 : t ≤ (1009 / 8000 : ℝ)
  · exact fmaxQ_leaf41 t (not_le.mp c40).le c41
  by_cases c42 : t ≤ (7039 / 32000 : ℝ)
  · exact fmaxQ_leaf42 t (not_le.mp c41).le c42
  by_cases c43 : t ≤ (31159 / 128000 : ℝ)
  · exact fmaxQ_leaf43 t (not_le.mp c42).le c43
  by_cases c44 : t ≤ (501547 / 2048000 : ℝ)
  · exact fmaxQ_leaf44 t (not_le.mp c43).le c44
  by_cases c45 : t ≤ (1006097 / 4096000 : ℝ)
  · exact fmaxQ_leaf45 t (not_le.mp c44).le c45
  by_cases c46 : t ≤ (3220111 / 13107200 : ℝ)
  · exact fmaxQ_leaf46 t (not_le.mp c45).le c46
  by_cases c47 : t ≤ (32204113 / 131072000 : ℝ)
  · exact fmaxQ_leaf47 t (not_le.mp c46).le c47
  by_cases c48 : t ≤ (64411229 / 262144000 : ℝ)
  · exact fmaxQ_leaf48 t (not_le.mp c47).le c48
  by_cases c49 : t ≤ (8051779 / 32768000 : ℝ)
  · exact fmaxQ_leaf49 t (not_le.mp c48).le c49
  by_cases c50 : t ≤ (4027391 / 16384000 : ℝ)
  · exact fmaxQ_leaf50 t (not_le.mp c49).le c50
  by_cases c51 : t ≤ (2015197 / 8192000 : ℝ)
  · exact fmaxQ_leaf51 t (not_le.mp c50).le c51
  by_cases c52 : t ≤ (10091 / 40960 : ℝ)
  · exact fmaxQ_leaf52 t (not_le.mp c51).le c52
  by_cases c53 : t ≤ (127639 / 512000 : ℝ)
  · exact fmaxQ_leaf53 t (not_le.mp c52).le c53
  by_cases c54 : t ≤ (65321 / 256000 : ℝ)
  · exact fmaxQ_leaf54 t (not_le.mp c53).le c54
  by_cases c55 : t ≤ (17081 / 64000 : ℝ)
  · exact fmaxQ_leaf55 t (not_le.mp c54).le c55
  by_cases c56 : t ≤ (5021 / 16000 : ℝ)
  · exact fmaxQ_leaf56 t (not_le.mp c55).le c56
  exact fmaxQ_leaf57 t (not_le.mp c56).le h2

end

end D4Packing.Bridge
