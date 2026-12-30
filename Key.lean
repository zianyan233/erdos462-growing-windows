import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Quantitative passage from triangular windows to a sharp closed interval. -/

namespace VariableWindows

noncomputable def tent (h x : ℝ) : ℝ := max 0 (1 - |x| / h)
noncomputable def ramp (h x : ℝ) : ℝ := if x < 0 then 0 else max 0 (1 - x / h)
noncomputable def box (h x : ℝ) : ℝ := if 0 ≤ x ∧ x ≤ 2*h then 1 else 0

theorem ramp_le {h : ℝ} (x : ℝ) : 0 ≤ ramp h x ∧ ramp h x ≤ tent h x := by
  unfold ramp tent
  split
  · exact ⟨le_rfl, le_max_left _ _⟩
  · rename_i hx
    rw [abs_of_nonneg (not_lt.mp hx)]
    exact ⟨le_max_left _ _, le_rfl⟩

theorem split_ramp {h : ℝ} (hh : 0 < h) (x : ℝ) :
    ramp (2*h) x = ramp h x + tent h (x-h) / 2 := by
  unfold ramp tent
  by_cases a : x < 0
  · rw [ite_eq_left a, ite_eq_left a, abs_of_neg (by linarith), max_eq_left (by
      rw [sub_nonpos, le_div_iff₀ hh]; linarith)]
    ring
  rw [ite_eq_right a, ite_eq_right a]
  rcases le_total x h with b | b
  · rw [abs_of_nonpos (by linarith), max_eq_right (by
          rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 2*h)]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_iff₀ hh]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_iff₀ hh]; linarith)]
    field_simp
    ring
  rw [abs_of_nonneg (by linarith), max_eq_left (show 1-x/h ≤ 0 by
    rw [sub_nonpos, le_div_iff₀ hh]; linarith)]
  rcases le_total x (2*h) with c | c
  · rw [max_eq_right (by rw [sub_nonneg, div_le_iff₀ (by positivity : 0 < 2*h)]; linarith),
        max_eq_right (by rw [sub_nonneg, div_le_iff₀ hh]; linarith)]
    field_simp
    ring
  · rw [max_eq_left (by rw [sub_nonpos, le_div_iff₀ (by positivity : 0 < 2*h)]; linarith),
        max_eq_left (by rw [sub_nonpos, le_div_iff₀ hh]; linarith)]
    ring

theorem box_split {h : ℝ} (hh : 0 < h) (x : ℝ) :
    box h x = tent h (x-h) + (ramp h x + ramp h (2*h-x)) := by
  unfold box ramp tent
  have H (u : ℝ) (hu : h ≤ u) : max 0 (1 - u/h) = 0 := by
    rw [max_eq_left]; rw [sub_nonpos, le_div_iff₀ hh]; linarith
  have K (u : ℝ) (hu : u ≤ h) : max 0 (1 - u/h) = 1 - u/h := by
    rw [max_eq_right]; rw [sub_nonneg, div_le_iff₀ hh]; linarith
  by_cases a : x < 0
  · rw [ite_eq_right (by exact fun t ↦ a.not_ge t.1), ite_eq_left a,
        ite_eq_right (by linarith), abs_of_neg (by linarith),
        H _ (by linarith), H _ (by linarith)]
    ring
  by_cases b : 2*h < x
  · rw [ite_eq_right (by exact fun t ↦ b.not_ge t.2), ite_eq_right a,
        ite_eq_left (by linarith), abs_of_pos (by linarith),
        H _ (by linarith), H _ (by linarith)]
    ring
  rw [ite_eq_left ⟨not_lt.mp a, not_lt.mp b⟩, ite_eq_right a, ite_eq_right (by linarith)]
  rcases le_total x h with c | c
  · rw [abs_of_nonpos (by linarith), K _ (by linarith), K _ c, H _ (by linarith)]
    field_simp
    ring
  · rw [abs_of_nonneg (by linarith), K _ (by linarith), H _ c, K _ (by linarith)]
    field_simp
    ring

/-- The only properties of integration needed below. -/
structure Mass where
  val : (ℝ → ℝ) → ℝ
  add : ∀ f g, val (fun x ↦ f x + g x) = val f + val g
  mono : ∀ {f g}, (∀ x, f x ≤ g x) → val f ≤ val g

variable (m : Mass)

theorem half (f : ℝ → ℝ) : m.val (fun x ↦ f x / 2) = m.val f / 2 := by
  have h := m.add (fun x ↦ f x / 2) (fun x ↦ f x / 2)
  rw [show (fun x ↦ f x / 2 + f x / 2) = f by funext; ring] at h
  linarith

theorem ramp_error (u : ℝ → ℝ) {d A E : ℝ} (hd : 0 < d) (ha : 0 ≤ A)
    (he : 0 ≤ E) (n : ℕ) {H : ℝ} (hl : d ≤ H) (hu : H ≤ 2^n * (2*d))
    (test : ∀ h, d ≤ h → h ≤ H → ∀ z, 0 ≤ z → z ≤ H →
      |m.val (fun x ↦ tent h (u x - z)) - h*A| ≤ E) :
    |m.val (fun x ↦ ramp H (u x)) - H*A/2| ≤ d*A + (1+(n:ℝ)/2)*E := by
  have small (r : ℝ) (hr : d ≤ r) (hr' : r ≤ 2*d)
      (ht : |m.val (fun x ↦ tent r (u x)) - r*A| ≤ E) :
      |m.val (fun x ↦ ramp r (u x)) - r*A/2| ≤ d*A + E := by
    have zero : m.val (fun _ ↦ 0) = 0 := by
      have Z := m.add (fun _ ↦ 0) (fun _ ↦ 0)
      simp only [zero_add] at Z
      linarith
    have lo : 0 ≤ m.val (fun x ↦ ramp r (u x)) :=
      zero ▸ m.mono (f := fun _ ↦ 0) (fun x ↦ (ramp_le (u x)).1)
    have hi : m.val (fun x ↦ ramp r (u x)) ≤ m.val (fun x ↦ tent r (u x)) :=
      m.mono (fun x ↦ (ramp_le (u x)).2)
    rw [abs_le] at ht ⊢
    constructor <;> nlinarith
  induction n generalizing H with
  | zero =>
    simp only [pow_zero, one_mul] at hu
    simpa using small H hl hu (by simpa using test H hl le_rfl 0 le_rfl (by linarith))
  | succ n ih =>
    by_cases b : H ≤ 2*d
    · have t := small H hl b (by simpa using test H hl le_rfl 0 le_rfl (by linarith))
      exact t.trans (by push_cast; nlinarith [show 0 ≤ (n:ℝ) by positivity])
    have h : d ≤ H/2 := by linarith
    have l : H/2 ≤ H := by linarith
    have i := ih h (by rw [pow_succ] at hu; linarith)
      (fun r hr hr' z hz hz' ↦ test r hr (hr'.trans l) z hz (hz'.trans l))
    have j := test (H/2) h l (H/2) (by linarith) l
    have id : (fun x ↦ ramp H (u x)) = fun x ↦
        ramp (H/2) (u x) + tent (H/2) (u x-H/2)/2 := by
      funext x
      simpa only [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0), two_mul,
        add_halves] using split_ramp (show 0 < H/2 by linarith) (u x)
    rw [id, m.add, half]
    rw [abs_le] at i j ⊢
    push_cast
    constructor <;> linarith

/-- The sharp-window error grows linearly with the number of halvings. -/
theorem sharp_error {d H A E : ℝ} (hd : 0 < d) (ha : 0 ≤ A) (he : 0 ≤ E)
    (n : ℕ) (hl : d ≤ H) (hu : H ≤ 2^n * (2*d))
    (test : ∀ h, d ≤ h → h ≤ H → ∀ z, 0 ≤ z → z ≤ 2*H →
      |m.val (fun x ↦ tent h (x - z)) - h*A| ≤ E) :
    |m.val (box H) - 2*H*A| ≤ 2*d*A + (3+(n:ℝ))*E := by
  have hp : 0 < H := lt_of_lt_of_le hd hl
  have i := ramp_error m (fun x ↦ x) hd ha he n hl hu
    (fun h a b z c e ↦ test h a b z c (by linarith))
  have j := ramp_error m (fun x ↦ 2*H-x) hd ha he n hl hu (by
    intro h a b z c e
    have flip : (fun x ↦ tent h (2*H-x-z)) = fun x ↦ tent h (x-(2*H-z)) := by
      funext x
      unfold tent
      rw [show 2*H-x-z = -(x-(2*H-z)) by ring, abs_neg]
    rw [flip]
    exact test h a b _ (by linarith) (by linarith))
  have k := test H hl le_rfl H hp.le (by linarith)
  have id : box H = fun x ↦ tent H (x-H) + (ramp H x + ramp H (2*H-x)) :=
    funext (box_split hp)
  rw [id, m.add, m.add]
  rw [abs_le] at i j k ⊢
  constructor <;> linarith

/-- One more exact moment leaves a positive remainder bounded uniformly up to L/2. -/
theorem remainder (z : ℝ) (k : ℕ) (hz : 0 ≤ z) (hb : z ≤ 1/4) :
    0 ≤ z^(k+1) / (1-z) ∧ z^(k+1) / (1-z) ≤ 4/3 * z^(k+1) := by
  have h : 0 < 1-z := by linarith
  refine ⟨by positivity, (div_le_iff₀ h).mpr ?_⟩
  nlinarith [mul_nonneg (show 0 ≤ z^(k+1) by positivity) (sub_nonneg.mpr hb)]

theorem factor_expansion {L t : ℝ} (hL : 0 < L) (ht : 0 ≤ t) (hu : t ≤ L / 2) :
    let z := (t/L)^2
    |1/(1-z) - (1+z)| ≤ (4/3)*z^2 := by
  intro z
  have h0 : 0 ≤ z := sq_nonneg _
  have hb : z ≤ 1/4 := by
    have a : t/L ≤ 1/2 := (div_le_iff₀ hL).mpr (by linarith)
    have b : 0 ≤ t/L := by positivity
    unfold z
    nlinarith
  have id : 1/(1-z) - (1+z) = z^2/(1-z) := by
    have h : 1-z ≠ 0 := by linarith
    field_simp
    ring
  have m' := remainder z 1 h0 hb
  rw [id, abs_of_nonneg m'.1]
  exact m'.2

/-- Matched prime logarithms on the hard window. -/
theorem weight_identity {M u s : ℝ} (a : 0 < M+u) (b : 0 < M-u) :
    (M+u)*(M-u+s)/(M^2-u^2) = 1+s/(M-u) := by
  rw [sq_sub_sq]
  field_simp

/-- The three-factor log-density has no linear term at the balanced point. -/
noncomputable def den (b z : ℝ) := (1-b)*(1+b*z)*(1+b*(1-z))

theorem triple_identity (b z : ℝ) :
    den b z = 1 - ((1-z+z^2)*b^2 + z*(1-z)*b^3) := by
  unfold den
  ring

/-- Uniform error on the whole scaled triangular integration domain. -/
theorem triple_error {b z : ℝ} (hb : 0 ≤ b) (hc : b ≤ 1/4)
    (hz : -1 ≤ z) (ht : z ≤ 1/2) :
    |1 / den b z - (1 + ((1-z+z^2)*b^2 + z*(1-z)*b^3))| ≤ 32*b^4 := by
  let q := (1-z+z^2)*b^2 + z*(1-z)*b^3
  have a : 0 ≤ 1-z+z^2 := by nlinarith [sq_nonneg z]
  have b' : 1-z+z^2 ≤ 3 := by nlinarith
  have c : -2 ≤ z*(1-z) := by nlinarith
  have e : z*(1-z) ≤ 2 := by nlinarith
  have hq : -4*b^2 ≤ q ∧ q ≤ 4*b^2 := by
    have t : b^3 ≤ b^2/4 := by nlinarith [mul_nonneg (sq_nonneg b) (sub_nonneg.mpr hc)]
    unfold q
    constructor
    · nlinarith [mul_nonneg a (sq_nonneg b), mul_le_mul_of_nonneg_right c (pow_nonneg hb 3)]
    · nlinarith [mul_le_mul_of_nonneg_right b' (sq_nonneg b),
        mul_le_mul_of_nonneg_right e (pow_nonneg hb 3)]
  have p : 1/2 ≤ 1-q := by nlinarith [hq.2]
  have hpos : 0 < 1-q := by linarith
  have eq : 1/(1-q)-(1+q)=q^2/(1-q) := by
    field_simp
    ring
  rw [triple_identity]
  change |1/(1-q)-(1+q)| ≤ _
  rw [eq, abs_of_nonneg (by positivity), div_le_iff₀ hpos]
  have ht' : q^2 ≤ 16*b^4 := by
    nlinarith [mul_nonneg (sub_nonneg.mpr hq.2) (sub_nonneg.mpr hq.1)]
  nlinarith [mul_le_mul_of_nonneg_left p (show 0 ≤ 32*b^4 by positivity)]

theorem triple_scale {L D : ℝ} (hl : 0 < L) :
    D*L^2 / (2*L/3)^3 *
        (3/2 + (27/2)/(2*L/3)^2 - 18/(2*L/3)^3) =
    (81/16)*D/L * (1 + 81/(4*L^2) - 81/(2*L^3)) := by
  field_simp
  ring

#print axioms sharp_error
#print axioms factor_expansion
#print axioms weight_identity
#print axioms triple_identity
#print axioms triple_error
#print axioms triple_scale
end VariableWindows
