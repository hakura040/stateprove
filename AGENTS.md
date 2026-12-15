# Highest priority for agents — protect commit email privacy

最優先事項。個人メールを Git に記録・公開しない。新規クローン、別の
worktree、配布用のブランチ、再生成、履歴編集、タグ作成にも適用する。

Before making any commit or pushing any ref, including site deployments:

1. Check the target remote and the **effective** author and committer using
   git var GIT_AUTHOR_IDENT and git var GIT_COMMITTER_IDENT. Never echo a
   personal address in output. Do not assume the global Git identity is safe.
2. Set user.email locally to the verified GitHub noreply identity belonging to
   the current author. Do not borrow a maintainer's address. Install the guard
   below for every new checkout. If other hooks exist, preserve and chain them.
3. Run node scripts/guard-identity.cjs before committing. Check every outgoing
   commit, including merges, both identities, message trailers and taggers.
   Never bypass a failed check. If an unsafe commit is already public, report it
   privately and obtain authorization before rewriting shared history.
4. Only publish reviewed files from public history. Never push private history.

Install in a clean clone with no existing hooks (POSIX shell):

~~~sh
node scripts/guard-identity.cjs
hooks=$(git rev-parse --git-path hooks)
mkdir -p "$hooks"
for hook in pre-commit pre-push; do
  test ! -e "$hooks/$hook" || exit 1
  cp scripts/guard-identity.cjs "$hooks/$hook"
  chmod +x "$hooks/$hook"
done
~~~

Git does not copy hooks on clone. The guard also works in a Pages checkout
when installed from a reviewed copy of the script.
