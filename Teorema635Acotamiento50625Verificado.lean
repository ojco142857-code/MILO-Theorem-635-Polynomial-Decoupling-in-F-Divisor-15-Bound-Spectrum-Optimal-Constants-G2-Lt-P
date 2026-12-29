import Mathlib.Tactic.NormNum
import Teorema635Acotamiento50625

namespace CuadradosMagicos3x3.Nivel3

/-!
# Verificación estructural y motores del Teorema #635 de MILO (`acotamiento_50625_y_625_c2`)

Contiene cuatro motores independientes y el Teorema Maestro:
1. `motor1_espectro_cotas_por_g_635`: jerarquía completa de cotas sobre `(G, P)` por umbrales
   divisores de `15` (`g ≥ 3 ⇒ G < 25*F^4 ∧ P < 625*F^8`; `g ≥ 5 ⇒ G < 9*F^4 ∧ P < 81*F^8`;
   `g ≥ 15 ⇒ G < F^4 ∧ P < F^8`).
2. `motor2_cota_universal_g_y_caso_F1_635`: cota universal estricta `g < 15 * F^2` y
   especialización exacta para `F = 1` (`g ≤ 14`, `G ≤ 224`, `P ≤ 50624`; y si `g ≥ 3`, `P ≤ 624`).
3. `motor3_optimalidad_constantes_225_50625_625_635`: testigos enteros exactos que demuestran que
   ninguna de las constantes `225`, `50625` ni `625` puede rebajarse en una unidad (`224`, `50624`, `624`).
4. `motor4_necesidad_hipotesis_G2_lt_P_635`: necesidad estricta de la hipótesis cuadrática
   `G^2 < P` mediante el testigo explícito `(F = 1, G = 1000, P = 100000, g = 1)`, donde se cumple
   `g^2 * P^2 < 225 * F^4 * G^3` pero fallan ambas cotas `g^2 * G < 225 * F^4` y `g^4 * P < 50625 * F^8`.
5. `teorema_635_maestro_acotamiento_50625`: conjunción maestra de `#635` y los cuatro motores.
-/

/-- **Motor 1 (Jerarquía exacta de cotas por divisores de `15`):**
Bajo las hipótesis del Teorema `#635`:
- `3 ≤ g → G < 25 * F^4 ∧ P < 625 * F^8`,
- `5 ≤ g → G < 9 * F^4 ∧ P < 81 * F^8`,
- `15 ≤ g → G < F^4 ∧ P < F^8`. -/
theorem motor1_espectro_cotas_por_g_635
    (F G P g : ℤ)
    (hF : 0 < F) (hG : 0 < G) (hP : 0 < P) (hg : 0 < g)
    (hG2P : G ^ 2 < P)
    (h15 : g ^ 2 * P ^ 2 < 225 * F ^ 4 * G ^ 3) :
    (3 ≤ g → G < 25 * F ^ 4 ∧ P < 625 * F ^ 8) ∧
    (5 ≤ g → G < 9 * F ^ 4 ∧ P < 81 * F ^ 8) ∧
    (15 ≤ g → G < F ^ 4 ∧ P < F ^ 8) := by
  have hmain := acotamiento_50625_y_625_c2 F G P g hF hG hP hg hG2P h15
  have hG_bd := hmain.1
  have hP_bd := hmain.2.1
  refine ⟨?_, ?_, ?_⟩
  · intro hg3
    have hg2 : 9 ≤ g ^ 2 := by nlinarith
    have h9G : 9 * G ≤ g ^ 2 * G := mul_le_mul_of_nonneg_right hg2 (le_of_lt hG)
    exact ⟨by linarith, hmain.2.2 hg3⟩
  · intro hg5
    have hg2 : 25 ≤ g ^ 2 := by nlinarith
    have hg4 : 625 ≤ g ^ 4 := by nlinarith
    have h25G : 25 * G ≤ g ^ 2 * G := mul_le_mul_of_nonneg_right hg2 (le_of_lt hG)
    have h625P : 625 * P ≤ g ^ 4 * P := mul_le_mul_of_nonneg_right hg4 (le_of_lt hP)
    exact ⟨by linarith, by linarith⟩
  · intro hg15
    have hg2 : 225 ≤ g ^ 2 := by nlinarith
    have hg4 : 50625 ≤ g ^ 4 := by nlinarith
    have h225G : 225 * G ≤ g ^ 2 * G := mul_le_mul_of_nonneg_right hg2 (le_of_lt hG)
    have h50625P : 50625 * P ≤ g ^ 4 * P := mul_le_mul_of_nonneg_right hg4 (le_of_lt hP)
    exact ⟨by linarith, by linarith⟩

/-- **Motor 2 (Cota universal `g < 15 * F^2` y especialización exacta `F = 1`):**
1. Bajo las hipótesis de `#635`, siempre se cumple `g < 15 * F^2`.
2. En el caso `F = 1`, necesariamente `g ≤ 14`, `G ≤ 224`, `P ≤ 50624` y, si `3 ≤ g`, `P ≤ 624`. -/
theorem motor2_cota_universal_g_y_caso_F1_635
    (F G P g : ℤ)
    (hF : 0 < F) (hG : 0 < G) (hP : 0 < P) (hg : 0 < g)
    (hG2P : G ^ 2 < P)
    (h15 : g ^ 2 * P ^ 2 < 225 * F ^ 4 * G ^ 3) :
    g < 15 * F ^ 2 ∧
    (F = 1 → g ≤ 14 ∧ G ≤ 224 ∧ P ≤ 50624 ∧ (3 ≤ g → P ≤ 624)) := by
  have hmain := acotamiento_50625_y_625_c2 F G P g hF hG hP hg hG2P h15
  have hG1 : 1 ≤ G := by omega
  have hg2_lt : g ^ 2 < (15 * F ^ 2) ^ 2 := by
    have hle : g ^ 2 ≤ g ^ 2 * G := by nlinarith
    have h225 : 225 * F ^ 4 = (15 * F ^ 2) ^ 2 := by ring
    linarith [hmain.1]
  have hg_lt : g < 15 * F ^ 2 := by
    by_contra hnot
    have hge : 15 * F ^ 2 ≤ g := le_of_not_gt hnot
    have hF2_nn : 0 ≤ 15 * F ^ 2 := by positivity
    nlinarith
  refine ⟨hg_lt, ?_⟩
  intro hF1
  subst hF1
  have hg1 : 1 ≤ g ^ 2 := by nlinarith
  have hg4_1 : 1 ≤ g ^ 4 := by nlinarith
  have hG_le : G ≤ 224 := by
    have hle : G ≤ g ^ 2 * G := by nlinarith
    have h1 : g ^ 2 * G < 225 := by simpa using hmain.1
    omega
  have hP_le : P ≤ 50624 := by
    have hle : P ≤ g ^ 4 * P := by nlinarith
    have h1 : g ^ 4 * P < 50625 := by simpa using hmain.2.1
    omega
  refine ⟨by omega, hG_le, hP_le, ?_⟩
  intro hg3
  have hP625 : P < 625 := by simpa using hmain.2.2 hg3
  omega

/-- **Motor 3 (Optimalidad exacta de las constantes `225`, `50625` y `625`):**
1. Para `225`: con `(F = 1, g = 1, G = 224, P = 50287)` se cumplen todas las hipótesis de `#635`
   y `g^2 * G = 224 * F^4` (no puede reemplazarse `225` por `224`).
2. Para `50625`: con `(F = 10, g = 1, G = 2249999, P = 5062496625000)` se cumplen todas las
   hipótesis de `#635` y `g^4 * P > 50624 * F^8` (no puede reemplazarse `50625` por `50624`).
3. Para `625`: con `(F = 10, g = 3, G = 249999, P = 62499625000)` se cumplen todas las hipótesis
   de `#635` con `3 ≤ g` y `P > 624 * F^8` (no puede reemplazarse `625` por `624`). -/
theorem motor3_optimalidad_constantes_225_50625_625_635 :
    ((224 : ℤ) ^ 2 < 50287 ∧
      (1 : ℤ) ^ 2 * 50287 ^ 2 < 225 * 1 ^ 4 * 224 ^ 3 ∧
      (1 : ℤ) ^ 2 * 224 = 224 * 1 ^ 4) ∧
    ((2249999 : ℤ) ^ 2 < 5062496625000 ∧
      (1 : ℤ) ^ 2 * 5062496625000 ^ 2 < 225 * 10 ^ 4 * 2249999 ^ 3 ∧
      50624 * (10 : ℤ) ^ 8 < 1 ^ 4 * 5062496625000) ∧
    ((249999 : ℤ) ^ 2 < 62499625000 ∧
      (3 : ℤ) ^ 2 * 62499625000 ^ 2 < 225 * 10 ^ 4 * 249999 ^ 3 ∧
      624 * (10 : ℤ) ^ 8 < 62499625000) := by
  refine ⟨⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩,
    ⟨by norm_num, by norm_num, by norm_num⟩⟩

/-- **Motor 4 (Necesidad estricta de la hipótesis `G^2 < P`):**
Sin `G^2 < P`, el testigo `(F = 1, G = 1000, P = 100000, g = 1)` satisface todas las demás
hipótesis (`0 < F, G, P, g` y `g^2 * P^2 < 225 * F^4 * G^3`), pero violenta simultáneamente
`g^2 * G < 225 * F^4` y `g^4 * P < 50625 * F^8`. -/
theorem motor4_necesidad_hipotesis_G2_lt_P_635 :
    (0 < (1 : ℤ) ∧ 0 < (1000 : ℤ) ∧ 0 < (100000 : ℤ) ∧
      (1 : ℤ) ^ 2 * 100000 ^ 2 < 225 * 1 ^ 4 * 1000 ^ 3 ∧
      ¬ ((1000 : ℤ) ^ 2 < 100000) ∧
      ¬ ((1 : ℤ) ^ 2 * 1000 < 225 * 1 ^ 4) ∧
      ¬ ((1 : ℤ) ^ 4 * 100000 < 50625 * 1 ^ 8)) := by
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Teorema Maestro del Teorema #635 de MILO (`acotamiento_50625_y_625_c2`):**
Reúne `#635` junto con sus cuatro motores estructurales. -/
theorem teorema_635_maestro_acotamiento_50625 :
    (∀ F G P g : ℤ, 0 < F → 0 < G → 0 < P → 0 < g → G ^ 2 < P →
      g ^ 2 * P ^ 2 < 225 * F ^ 4 * G ^ 3 →
      (g ^ 2 * G < 225 * F ^ 4) ∧
      (g ^ 4 * P < 50625 * F ^ 8) ∧
      (3 ≤ g → P < 625 * F ^ 8) ∧
      (15 ≤ g → G < F ^ 4 ∧ P < F ^ 8) ∧
      g < 15 * F ^ 2) ∧
    ((2249999 : ℤ) ^ 2 < 5062496625000 ∧
      (1 : ℤ) ^ 2 * 5062496625000 ^ 2 < 225 * 10 ^ 4 * 2249999 ^ 3 ∧
      50624 * (10 : ℤ) ^ 8 < 1 ^ 4 * 5062496625000) ∧
    ((1 : ℤ) ^ 2 * 100000 ^ 2 < 225 * 1 ^ 4 * 1000 ^ 3 ∧
      ¬ ((1 : ℤ) ^ 2 * 1000 < 225 * 1 ^ 4) ∧
      ¬ ((1 : ℤ) ^ 4 * 100000 < 50625 * 1 ^ 8)) := by
  refine ⟨?_, motor3_optimalidad_constantes_225_50625_625_635.2.1,
    ⟨motor4_necesidad_hipotesis_G2_lt_P_635.2.2.2.1,
     motor4_necesidad_hipotesis_G2_lt_P_635.2.2.2.2.2.1,
     motor4_necesidad_hipotesis_G2_lt_P_635.2.2.2.2.2.2⟩⟩
  intro F G P g hF hG hP hg hG2P h15
  have h1 := acotamiento_50625_y_625_c2 F G P g hF hG hP hg hG2P h15
  have h2 := motor1_espectro_cotas_por_g_635 F G P g hF hG hP hg hG2P h15
  have h3 := motor2_cota_universal_g_y_caso_F1_635 F G P g hF hG hP hg hG2P h15
  exact ⟨h1.1, h1.2.1, h1.2.2, h2.2.2, h3.1⟩

#print axioms acotamiento_50625_y_625_c2
#print axioms motor1_espectro_cotas_por_g_635
#print axioms motor2_cota_universal_g_y_caso_F1_635
#print axioms motor3_optimalidad_constantes_225_50625_625_635
#print axioms motor4_necesidad_hipotesis_G2_lt_P_635
#print axioms teorema_635_maestro_acotamiento_50625

end CuadradosMagicos3x3.Nivel3
