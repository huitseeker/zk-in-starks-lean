# Vendored Span snapshot

This is a small vendored snapshot of the local `span-lea` tool used by
`scripts/generate_verso_comparison.py`.

It is checked in because the local Span commit used for the paper parser and
graph rendering is not fetchable from a public GitHub ref. The CI workflow
installs this package from `vendor/span-lea` so the Verso comparison site can
be regenerated without relying on machine-local editable installs.
