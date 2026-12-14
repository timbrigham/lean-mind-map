"""The HTTP gate in front of the MCP endpoint.

A server on 127.0.0.1 is still reachable from any web page the user has open: a page can send
cross-site requests to localhost, and DNS rebinding can make a foreign name resolve to it. So
every request must carry the per-launch token printed at startup, a Host naming this machine,
and either no Origin or a localhost one. Everything else gets 403/421 before the MCP layer
sees it. The SDK's own DNS-rebinding check is enabled as well; this gate does not rely on it.
"""

from __future__ import annotations

import hmac
import secrets


def new_token() -> str:
    return secrets.token_urlsafe(32)


class Guard:
    def __init__(self, app, token: str, port: int):
        self.app = app
        self.token = token.encode()
        self.hosts = {f"127.0.0.1:{port}".encode(), f"localhost:{port}".encode()}
        self.origins = {f"http://127.0.0.1:{port}".encode(), f"http://localhost:{port}".encode()}

    async def __call__(self, scope, receive, send):
        if scope["type"] != "http":
            return await self.app(scope, receive, send)
        headers = dict(scope.get("headers") or [])
        status, why = 0, b""
        if headers.get(b"host") not in self.hosts:
            status, why = 421, b"Host not allowed"
        elif b"origin" in headers and headers[b"origin"] not in self.origins:
            status, why = 403, b"Origin not allowed"
        else:
            auth = headers.get(b"authorization", b"")
            given = auth[7:] if auth.lower().startswith(b"bearer ") else headers.get(b"x-lmm-token", b"")
            if not hmac.compare_digest(given, self.token):
                status, why = 401, b"missing or wrong token"
        if status:
            await send({"type": "http.response.start", "status": status,
                        "headers": [(b"content-type", b"text/plain")]})
            await send({"type": "http.response.body", "body": why})
            return
        return await self.app(scope, receive, send)
