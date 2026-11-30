import Mathlib

namespace DyadicLayer

variable {A : Type*} [AddCommGroup A]

def torsionAt (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) (2 ^ n)).ker

def layerAt (n : ℕ) : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) 2).ker ⊓
    (nsmulAddMonoidHom (α := A) (2 ^ n)).range

/-- Multiplication by 2^n maps the next torsion subgroup onto the nth layer. -/
theorem image_next (n : ℕ) :
    (torsionAt (A := A) (n + 1)).map (nsmulAddMonoidHom (α := A) (2 ^ n)) =
      layerAt n := by
  ext x
  constructor
  · rintro ⟨y, hy, rfl⟩
    refine ⟨?_, ⟨y, rfl⟩⟩
    change (2 : ℕ) • ((2 ^ n : ℕ) • y) = 0
    change (2 ^ (n + 1) : ℕ) • y = 0 at hy
    simpa only [pow_succ', mul_smul] using hy
  · rintro ⟨hx, y, rfl⟩
    refine ⟨y, ?_, rfl⟩
    change (2 ^ (n + 1) : ℕ) • y = 0
    change (2 : ℕ) • ((2 ^ n : ℕ) • y) = 0 at hx
    simpa only [pow_succ', mul_smul] using hx

/-- The next torsion count is the previous count times the layer count. -/
theorem card_step (n : ℕ) :
    Nat.card (torsionAt (A := A) (n + 1)) =
      Nat.card (torsionAt (A := A) n) * Nat.card (layerAt (A := A) n) := by
  let f := (nsmulAddMonoidHom (α := A) (2 ^ n)).comp
    (torsionAt (A := A) (n + 1)).subtype
  have hr : f.range = layerAt n := by
    rw [← image_next]
    ext x
    constructor
    · rintro ⟨⟨y, hy⟩, rfl⟩
      exact ⟨y, hy, rfl⟩
    · rintro ⟨y, hy, rfl⟩
      exact ⟨⟨y, hy⟩, rfl⟩
  have inc : torsionAt (A := A) n ≤ torsionAt (n + 1) := by
    intro x hx
    change (2 ^ n : ℕ) • x = 0 at hx
    change (2 ^ (n + 1) : ℕ) • x = 0
    rw [pow_succ', mul_smul, hx, nsmul_zero]
  let e : f.ker ≃ torsionAt (A := A) n :=
    { toFun := fun x => ⟨x.val.val, x.property⟩
      invFun := fun x => ⟨⟨x.val, inc x.property⟩, x.property⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  calc
    _ = Nat.card f.ker * Nat.card f.range := (AddSubgroup.card_ker_mul_card_range f).symm
    _ = _ := by rw [hr, Nat.card_congr e]

def persistent (A : Type*) [AddCommGroup A] : AddSubgroup A :=
  (nsmulAddMonoidHom (α := A) 2).ker ⊓
    ⨅ n : ℕ, (nsmulAddMonoidHom (α := A) (2 ^ n)).range

theorem layer_antitone : Antitone (layerAt (A := A)) := by
  intro m n h x hx
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
  obtain ⟨y, hy⟩ := hx.2
  refine ⟨hx.1, (2 ^ k : ℕ) • y, ?_⟩
  change (2 ^ m : ℕ) • ((2 ^ k : ℕ) • y) = x
  change (2 ^ (m + k) : ℕ) • y = x at hy
  rwa [← mul_smul, ← pow_add]

theorem stabilises [Finite ((nsmulAddMonoidHom (α := A) 2).ker)] :
    ∃ N : ℕ, ∀ n ≥ N, layerAt (A := A) n = persistent A := by
  classical
  let T := (nsmulAddMonoidHom (α := A) 2).ker
  let _ : Fintype T := Fintype.ofFinite T
  let cutoff (x : T) := if h : ∃ k : ℕ, x.val ∉ layerAt k then h.choose else 0
  refine ⟨Finset.univ.sup cutoff, fun n hn => le_antisymm ?_ ?_⟩
  · intro x hx
    refine ⟨hx.1, AddSubgroup.mem_iInf.mpr fun k => ?_⟩
    by_contra hk
    let y : T := ⟨x, hx.1⟩
    have absent : ∃ j : ℕ, y.val ∉ layerAt j := ⟨k, fun hj => hk hj.2⟩
    have missed : y.val ∉ layerAt (cutoff y) := by
      simpa [cutoff, absent] using absent.choose_spec
    have hle : cutoff y ≤ n := (Finset.le_sup (f := cutoff) (Finset.mem_univ y)).trans hn
    exact missed (layer_antitone hle hx)
  · intro x hx
    exact ⟨hx.1, AddSubgroup.mem_iInf.mp hx.2 n⟩

theorem eventual_count [Finite ((nsmulAddMonoidHom (α := A) 2).ker)] :
    ∃ N : ℕ, ∀ n ≥ N, Nat.card (torsionAt (A := A) (n + 1)) =
      Nat.card (torsionAt (A := A) n) * Nat.card (persistent A) := by
  obtain ⟨N, hN⟩ := stabilises (A := A)
  exact ⟨N, fun n hn => (card_step n).trans (by rw [hN n hn])⟩

theorem finite_torsion [Finite ((nsmulAddMonoidHom (α := A) 2).ker)] (n : ℕ) :
    Finite (torsionAt (A := A) n) := by
  induction n with
  | zero =>
    have h : torsionAt (A := A) 0 = ⊥ := by
      ext x
      change (2 ^ 0 : ℕ) • x = 0 ↔ x = 0
      simp
    rw [h]
    infer_instance
  | succ n ih =>
    let g (x : layerAt (A := A) n) : (nsmulAddMonoidHom (α := A) 2).ker :=
      ⟨x.val, x.property.1⟩
    have : Finite (layerAt (A := A) n) :=
      Finite.of_injective g (fun _ _ h => Subtype.ext (congrArg (fun z : (nsmulAddMonoidHom (α := A) 2).ker => (z : A)) h))
    apply Nat.finite_of_card_ne_zero
    rw [card_step]
    exact mul_ne_zero Nat.card_pos.ne' Nat.card_pos.ne'

/-- Eventually the persistent layer has size equal to a ratio of two finite counts. -/
theorem eventual_ratio [Finite ((nsmulAddMonoidHom (α := A) 2).ker)] :
    ∃ N : ℕ, ∀ n ≥ N,
      Nat.card (torsionAt (A := A) (n + 1)) / Nat.card (torsionAt (A := A) n) =
        Nat.card (persistent A) := by
  obtain ⟨N, hN⟩ := eventual_count (A := A)
  refine ⟨N, fun n hn => ?_⟩
  have : Finite (torsionAt (A := A) n) := finite_torsion n
  rw [hN n hn, Nat.mul_div_cancel_left _ Nat.card_pos]

end DyadicLayer

#print axioms DyadicLayer.image_next

#print axioms DyadicLayer.card_step

#print axioms DyadicLayer.eventual_count

#print axioms DyadicLayer.finite_torsion

#print axioms DyadicLayer.eventual_ratio
