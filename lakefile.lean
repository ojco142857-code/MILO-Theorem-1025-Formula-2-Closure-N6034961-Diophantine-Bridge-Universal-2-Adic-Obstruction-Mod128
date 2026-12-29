import Lake
open Lake DSL

package «Teorema1025CertF26034961» where
  leanOptions := #[⟨`autoImplicit, false⟩]

require mathlib from git
  "https://github.com/leanprover-community/mathlib4.git" @ "v4.36.0"

@[default_target]
lean_lib «Teorema1025CertF26034961» where
  roots := #[`Teorema1025CertF26034961, `Teorema1025CertF26034961Verificado]
