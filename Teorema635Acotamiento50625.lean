import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Lean.Elab.Tactic.Omega

namespace CuadradosMagicos3x3.Nivel3

/-!
# Teorema #635 de MILO (`acotamiento_50625_y_625_c2`)

Extracto puro, fiel y autocontenido del Teorema `#635` del Índice Maestro de MILO,
procedente de `FORMAL_N3/AuditoriaSeccion8_17.lean` (Sección 8.17, líneas 207–273).

Establece el acotamiento polinomial mejorado por `F` solo en el régimen `c = 2` del Nivel 3:
bajo `F, G, P, g > 0`, `G^2 < P` y `g^2 * P^2 < 225 * F^4 * G^3`, se cumplen simultáneamente
`g^2 * G < 225 * F^4`, `g^4 * P < 50625 * F^8` y, cuando `3 ≤ g`, `P < 625 * F^8`.
-/

/-- **Teorema #635 de MILO (`acotamiento_50625_y_625_c2`):**
Corolario del acotamiento mejorado por `F` solo (`225` y `50625`; y `625` cuando `g ≥ 3`). -/
theorem acotamiento_50625_y_625_c2
    (F G P g : ℤ)
    (hF : 0 < F) (hG : 0 < G) (hP : 0 < P) (hg : 0 < g)
    (hG2P : G ^ 2 < P)
    (h15 : g ^ 2 * P ^ 2 < 225 * F ^ 4 * G ^ 3) :
    (g ^ 2 * G < 225 * F ^ 4) ∧
    (g ^ 4 * P < 50625 * F ^ 8) ∧
    (3 ≤ g → P < 625 * F ^ 8) := by
  have hg2_pos : 0 < g ^ 2 := by positivity
  have hG4_lt : G ^ 4 < P ^ 2 := by
    have h1 : G ^ 2 * G ^ 2 < P * P := mul_lt_mul'' hG2P hG2P (by positivity) (by positivity)
    have h2 : G ^ 2 * G ^ 2 = G ^ 4 := by ring
    have h3 : P * P = P ^ 2 := by ring
    linarith only [h1, h2, h3]
  have hG_bound : g ^ 2 * G < 225 * F ^ 4 := by
    have h1 : g ^ 2 * G ^ 4 < g ^ 2 * P ^ 2 := mul_lt_mul_of_pos_left hG4_lt hg2_pos
    have h2 : g ^ 2 * G ^ 4 < 225 * F ^ 4 * G ^ 3 := lt_trans h1 h15
    have hG3_pos : 0 < G ^ 3 := by positivity
    have hL : g ^ 2 * G ^ 4 = G ^ 3 * (g ^ 2 * G) := by ring
    have hR : 225 * F ^ 4 * G ^ 3 = G ^ 3 * (225 * F ^ 4) := by ring
    rw [hL, hR] at h2
    exact lt_of_mul_lt_mul_left h2 (le_of_lt hG3_pos)
  have hP_bound : g ^ 4 * P < 50625 * F ^ 8 := by
    have hG_nn : 0 ≤ g ^ 2 * G := by positivity
    have hG2_lt : (g ^ 2 * G) ^ 2 < (225 * F ^ 4) ^ 2 := by
      have := mul_lt_mul'' hG_bound hG_bound hG_nn hG_nn
      have hL : (g ^ 2 * G) * (g ^ 2 * G) = (g ^ 2 * G) ^ 2 := by ring
      have hR : (225 * F ^ 4) * (225 * F ^ 4) = (225 * F ^ 4) ^ 2 := by ring
      linarith only [this, hL, hR]
    have hG3_lt : (g ^ 2 * G) ^ 3 < (225 * F ^ 4) ^ 3 := by
      have := mul_lt_mul'' hG2_lt hG_bound (by positivity) hG_nn
      have hL : (g ^ 2 * G) ^ 2 * (g ^ 2 * G) = (g ^ 2 * G) ^ 3 := by ring
      have hR : (225 * F ^ 4) ^ 2 * (225 * F ^ 4) = (225 * F ^ 4) ^ 3 := by ring
      linarith only [this, hL, hR]
    have hg6_pos : 0 < g ^ 6 := by positivity
    have h1 : g ^ 8 * P ^ 2 < 225 * F ^ 4 * (g ^ 2 * G) ^ 3 := by
      have := mul_lt_mul_of_pos_left h15 hg6_pos
      have hL : g ^ 6 * (g ^ 2 * P ^ 2) = g ^ 8 * P ^ 2 := by ring
      have hR : g ^ 6 * (225 * F ^ 4 * G ^ 3) = 225 * F ^ 4 * (g ^ 2 * G) ^ 3 := by ring
      linarith only [this, hL, hR]
    have h2 : 225 * F ^ 4 * (g ^ 2 * G) ^ 3 < 225 * F ^ 4 * (225 * F ^ 4) ^ 3 :=
      mul_lt_mul_of_pos_left hG3_lt (by positivity)
    have h3 : (g ^ 4 * P) ^ 2 < (50625 * F ^ 8) ^ 2 := by
      have hL : g ^ 8 * P ^ 2 = (g ^ 4 * P) ^ 2 := by ring
      have hR : 225 * F ^ 4 * (225 * F ^ 4) ^ 3 = (50625 * F ^ 8) ^ 2 := by ring
      linarith only [h1, h2, hL, hR]
    by_contra hnot
    have hge0 : 50625 * F ^ 8 ≤ g ^ 4 * P := le_of_not_gt hnot
    have hge : (50625 * F ^ 8) ^ 2 ≤ (g ^ 4 * P) ^ 2 := by
      have hnn : 0 ≤ 50625 * F ^ 8 := by positivity
      have := mul_le_mul hge0 hge0 hnn (by positivity)
      have hL : (50625 * F ^ 8) * (50625 * F ^ 8) = (50625 * F ^ 8) ^ 2 := by ring
      have hR : (g ^ 4 * P) * (g ^ 4 * P) = (g ^ 4 * P) ^ 2 := by ring
      linarith only [this, hL, hR]
    linarith only [h3, hge]
  refine ⟨hG_bound, hP_bound, ?_⟩
  intro hg3
  have hg2 : 9 ≤ g ^ 2 := by
    have := mul_le_mul hg3 hg3 (by decide) (by omega)
    have hrew : g * g = g ^ 2 := by ring
    linarith only [this, hrew]
  have hg4 : 81 ≤ g ^ 4 := by
    have := mul_le_mul hg2 hg2 (by decide) (by positivity)
    have hrew : g ^ 2 * g ^ 2 = g ^ 4 := by ring
    linarith only [this, hrew]
  have h81P : 81 * P ≤ g ^ 4 * P := mul_le_mul_of_nonneg_right hg4 (le_of_lt hP)
  linarith only [h81P, hP_bound]

#print axioms acotamiento_50625_y_625_c2

end CuadradosMagicos3x3.Nivel3
