namespace VirtualTree

class Monoid (α : Type u) extends Mul α, One α where
  assoc: ∀ (a b c: α), a * b * c = a * (b * c)

  mul_one: ∀ a: α, a * 1 = a
  one_mul: ∀ a: α, 1 * a = a

theorem Monoid.one_is_unique {α : Type u} [Monoid α] (e : α)
    (he : ∀ a : α, e * a = a) : e = 1 := by
  rename_i m
  have h: e * 1 = 1 := by
    apply he
  rw [m.mul_one] at h
  exact h

end VirtualTree
