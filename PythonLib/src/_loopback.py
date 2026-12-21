"""HTTP servers listening inside this process, by port: `async f(method, path, query, headers, body) -> (status, headers, body)`."""
servers = {}
