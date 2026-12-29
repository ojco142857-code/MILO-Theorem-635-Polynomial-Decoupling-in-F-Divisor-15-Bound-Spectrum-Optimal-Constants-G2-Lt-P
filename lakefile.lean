import Lake
open Lake DSL

package «Teorema635Acotamiento50625» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema635Acotamiento50625» where
  roots := #[`Teorema635Acotamiento50625, `Teorema635Acotamiento50625Verificado]
